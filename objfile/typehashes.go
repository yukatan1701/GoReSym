package objfile

import (
	"bytes"
	"encoding/binary"
	"io"

	"github.com/mandiant/GoReSym/debug/pe"
)

// VisitTypeHashes reads the contiguous descriptors emitted by Go 1.27 and 1.28.
// It returns false when the binary needs the general-purpose metadata scanner.
func (f *File) VisitTypeHashes(version string, address uint64, visit func(uint32, string, uint64) error) (bool, error) {
	version = runtimeMinorVersion(version)
	if version != "1.27" && version != "1.28" {
		return false, nil
	}

	e := f.entries[0]
	pcln, data := e.typeHashSections()
	if len(pcln) == 0 || len(data) == 0 {
		return false, nil
	}

	var md *ModuleData
	var ptrSize uint64
	var littleEndian bool
	for _, section := range pcln {
		for _, order := range []binary.ByteOrder{binary.LittleEndian, binary.BigEndian} {
			var magic [6]byte
			order.PutUint32(magic[:], 0xfffffff1) // Go 1.20+ pclntab magic
			if section.find(magic[:], func(pclnVA uint64) bool {
				header, err := e.raw.read_memory(pclnVA, 8)
				if err != nil || len(header) != 8 {
					return false
				}
				if header[6] != 1 && header[6] != 2 && header[6] != 4 {
					return false
				}
				ptrSize = uint64(header[7])
				if ptrSize != 4 && ptrSize != 8 {
					return false
				}
				littleEndian = order == binary.LittleEndian
				md = e.findTypeModule(data, version, pclnVA, ptrSize, order)
				return md != nil
			}) {
				break
			}
		}
		if md != nil {
			break
		}
	}
	if md == nil {
		return false, nil
	}

	return true, e.visitTypeHashDescriptors(version, md, address, ptrSize, littleEndian, visit)

}

type typeHashSection struct {
	io.ReaderAt
	addr uint64
	size int64
}

func (s typeHashSection) find(needle []byte, visit func(uint64) bool) bool {
	const blockSize = 64 * 1024
	overlap := len(needle) - 1
	var buf [blockSize + 7]byte // enough overlap for an eight-byte pointer
	for offset := int64(0); offset < s.size; offset += blockSize {
		data := buf[:min(int64(blockSize+overlap), s.size-offset)]
		n, err := s.ReadAt(data, offset)
		data = data[:n]
		for start := 0; start < blockSize && start < len(data); {
			index := bytes.Index(data[start:], needle)
			if index < 0 || start+index >= blockSize {
				break
			}
			start += index
			if visit(s.addr + uint64(offset) + uint64(start)) {
				return true
			}
			start++
		}
		if err != nil {
			break
		}
	}
	return false
}

func (e *Entry) findTypeModule(sections []typeHashSection, version string, pclnVA, ptrSize uint64, order binary.ByteOrder) *ModuleData {
	var pointer [8]byte
	if ptrSize == 8 {
		order.PutUint64(pointer[:], pclnVA)
	} else {
		order.PutUint32(pointer[:], uint32(pclnVA))
	}
	var md *ModuleData
	for _, section := range sections {
		if section.find(pointer[:ptrSize], func(addr uint64) bool {
			if addr%ptrSize != 0 {
				return false
			}
			// The modern layout's last field of interest is textsectmap at word 45.
			raw, err := e.raw.read_memory(addr, 48*ptrSize)
			if err != nil || uint64(len(raw)) < 48*ptrSize {
				return false
			}
			is64bit, little := ptrSize == 8, order == binary.LittleEndian
			fields, err := parseModuleDataGeneric(raw, version, "1.20", is64bit, little)
			if err != nil || fields.Types == 0 || fields.Types >= fields.Etypes ||
				fields.Typedesclen < ptrSize || fields.Typedesclen > fields.Etypes-fields.Types {
				return false
			}
			md, _, err = e.validateAndConvertModuleData(fields, addr, is64bit, little, nil)
			return err == nil
		}) {
			return md
		}
	}
	return nil
}

func (e *Entry) typeHashSections() (pcln, data []typeHashSection) {
	switch f := e.raw.(type) {
	case *elfFile:
		for _, s := range f.elf.Sections {
			if s.ReaderAt == nil {
				continue
			}
			section := typeHashSection{s, s.Addr, int64(s.Size)}
			switch s.Name {
			case ".gopclntab", ".data.rel.ro.gopclntab":
				pcln = append(pcln, section)
			case ".go.module", ".noptrdata", ".data":
				data = append(data, section)
			}
		}
	case *machoFile:
		for _, s := range f.macho.Sections {
			section := typeHashSection{s, s.Addr, int64(s.Size)}
			switch s.Name {
			case "__gopclntab":
				pcln = append(pcln, section)
			case "__go_module", "__noptrdata", "__data":
				data = append(data, section)
			}
		}
	case *peFile:
		var base uint64
		switch header := f.pe.OptionalHeader.(type) {
		case *pe.OptionalHeader32:
			base = uint64(header.ImageBase)
		case *pe.OptionalHeader64:
			base = header.ImageBase
		default:
			return nil, nil
		}
		for _, s := range f.pe.Sections {
			section := typeHashSection{s, base + uint64(s.VirtualAddress), int64(s.Size)}
			switch s.Name {
			case ".rdata":
				pcln = append(pcln, section)
			case ".data":
				data = append(data, section)
			}
		}
	}
	return pcln, data
}

// Some descriptors are reachable only through a type reference or an itab.
func (e *Entry) visitTypeHashDescriptors(version string, md *ModuleData, address, ptrSize uint64, little bool, emit func(uint32, string, uint64) error) error {
	is64 := ptrSize == 8
	layout := getRtypeLayout(version)
	base := uint64(layout.BaseSize32)
	if is64 {
		base = uint64(layout.BaseSize64)
	}
	var order binary.ByteOrder = binary.BigEndian
	if little {
		order = binary.LittleEndian
	}
	readPtr := func(addr uint64) uint64 {
		value, _ := e.ReadPointerSizeMem(addr, is64, little)
		return value
	}
	seen := make(map[uint64]string)
	var visit func(uint64) (string, error)
	visit = func(addr uint64) (string, error) {
		if name, ok := seen[addr]; ok {
			return name, nil
		}
		if addr < md.Types || addr >= md.ETypes || md.ETypes-addr < base {
			return "", nil
		}
		header, err := e.raw.read_memory(addr, base)
		if err != nil || uint64(len(header)) < base {
			return "", nil
		}
		rt, _, err := parseRtypeGeneric(header, version, is64, little)
		if err != nil {
			return "", err
		}
		kind := Kind(rt.Kind & 0x1f)
		if kind == Invalid || kind > UnsafePointer || rt.Str >= md.ETypes-md.Types {
			return "", nil
		}
		name, ok := e.typeHashName(md.Types+rt.Str, md.ETypes, rt.Tflag)
		if !ok {
			return "", nil
		}
		seen[addr] = name
		extra := addr + base
		switch kind {
		case Chan:
			elem, err := visit(readPtr(extra))
			if err != nil {
				return "", err
			}
			if elem != "" {
				name = "chan(" + elem + ")"
				seen[addr] = name
			}
		case Pointer, Slice, Array, Map, Func, Interface, Struct:
			if err := e.visitTypeReferences(md, extra, ptrSize, kind, rt.Tflag, order, readPtr, func(addr uint64) error {
				_, err := visit(addr)
				return err
			}); err != nil {
				return "", err
			}
		}
		return name, emit(rt.Hash, name, rt.Size)
	}
	walk := func(addr uint64) error {
		_, err := visit(addr)
		return err
	}
	if address != 0 {
		return walk(address)
	}
	if err := e.walkTypeDescriptors(version, md, ptrSize, is64, little, walk); err != nil {
		return err
	}
	return e.walkInlineITabs(version, md, ptrSize, is64, little, func(addr uint64) error {
		if err := walk(readPtr(addr)); err != nil {
			return err
		}
		return walk(readPtr(addr + ptrSize))
	})
}

// Modern names store a flag byte, a varint length, and the name bytes.
func (e *Entry) typeHashName(addr, end uint64, flags tflag) (string, bool) {
	header, err := e.raw.read_memory(addr, min(1+binary.MaxVarintLen64, end-addr))
	if err != nil || len(header) < 2 {
		return "", false
	}
	length, width := binary.Uvarint(header[1:])
	if width <= 0 || uint64(1+width) > end-addr {
		return "", false
	}
	start := addr + uint64(1+width)
	if length == 0 || length > end-start {
		return "", false
	}
	if flags&tflagExtraStar != 0 {
		start++
		length--
	}
	if length == 0 {
		return "", false
	}
	raw, err := e.raw.read_memory(start, length)
	if err != nil || uint64(len(raw)) < length {
		return "", false
	}
	return string(raw), true
}

func (e *Entry) visitTypeReferences(md *ModuleData, extra, ptrSize uint64, kind Kind, flags tflag, order binary.ByteOrder, readPtr func(uint64) uint64, visit func(uint64) error) error {
	switch kind {
	case Pointer, Slice:
		return visit(readPtr(extra))
	case Array, Map:
		count := uint64(2) // element and slice
		if kind == Map {
			count = 3 // key, element and group
		}
		for i := uint64(0); i < count; i++ {
			if err := visit(readPtr(extra + i*ptrSize)); err != nil {
				return err
			}
		}
	case Func:
		counts, err := e.raw.read_memory(extra, 4)
		if err != nil || len(counts) != 4 {
			return nil
		}
		count := uint64(order.Uint16(counts)) + uint64(order.Uint16(counts[2:])&0x7fff)
		start := extra + ptrSize
		if flags&tflagUncommon != 0 {
			start += 16
		}
		for i := uint64(0); i < count; i++ {
			if err := visit(readPtr(start + i*ptrSize)); err != nil {
				return err
			}
		}
	case Interface, Struct:
		start := readPtr(extra + ptrSize)
		count := readPtr(extra + 2*ptrSize)
		stride := uint64(8)
		if kind == Struct {
			stride = 3 * ptrSize
		}
		if start < md.Types || start >= md.ETypes || count > (md.ETypes-start)/stride {
			return nil
		}
		for i := uint64(0); i < count; i++ {
			entry := start + i*stride
			var target uint64
			if kind == Struct {
				target = readPtr(entry + ptrSize)
			} else {
				offset, err := e.raw.read_memory(entry+4, 4)
				if err != nil || len(offset) != 4 {
					continue
				}
				target = md.Types + uint64(int32(order.Uint32(offset)))
			}
			if err := visit(target); err != nil {
				return err
			}
		}
	}
	return nil
}
