/*Copyright (C) 2022 Mandiant, Inc. All Rights Reserved.*/
package objfile

import (
	"encoding/binary"
	"fmt"

	"github.com/elliotchance/orderedmap"
)

func alignUp(value, alignment uint64) uint64 {
	return (value + alignment - 1) &^ (alignment - 1)
}

func (e *Entry) parseTypeDescriptors(version string, md *ModuleData, ptrSize uint64, is64bit, littleendian bool) ([]Type, error) {
	parsed := orderedmap.NewOrderedMap()
	err := e.walkTypeDescriptors(version, md, ptrSize, is64bit, littleendian, func(addr uint64) error {
		e.ParseType_impl(version, md, addr, is64bit, littleendian, parsed)
		return nil
	})
	if err != nil {
		return nil, err
	}

	types := make([]Type, 0, parsed.Len())
	for el := parsed.Front(); el != nil; el = el.Next() {
		types = append(types, el.Value.(Type))
	}
	return types, nil
}

func (e *Entry) walkTypeDescriptors(version string, md *ModuleData, ptrSize uint64, is64bit, littleendian bool, visit func(uint64) error) error {
	if md.Types > md.ETypes || md.Typedesclen > md.ETypes-md.Types || md.Types%ptrSize != 0 {
		return fmt.Errorf("invalid type descriptor range")
	}

	// runtime.types occupies the first pointer-sized word.
	for offset := ptrSize; offset < md.Typedesclen; {
		addr := md.Types + offset
		size, err := e.typeDescriptorSize(version, addr, is64bit, littleendian)
		if err != nil || size > md.Typedesclen-offset {
			return fmt.Errorf("invalid type descriptor at %#x", addr)
		}
		if err := visit(addr); err != nil {
			return err
		}
		next := offset + size
		if next == md.Typedesclen {
			break
		}
		offset = alignUp(next, ptrSize)
	}
	return nil
}

// typeDescriptorSize follows internal/abi.Type.DescriptorSize for Go 1.27 and 1.28.
func (e *Entry) typeDescriptorSize(version string, addr uint64, is64bit, littleendian bool) (uint64, error) {
	layout := getRtypeLayout(version)
	if layout == nil {
		return 0, fmt.Errorf("unknown runtime version: %s", version)
	}
	var order binary.ByteOrder = binary.BigEndian
	if littleendian {
		order = binary.LittleEndian
	}
	ptrSize, base := uint64(4), uint64(layout.BaseSize32)
	if is64bit {
		ptrSize, base = 8, uint64(layout.BaseSize64)
	}
	header, err := e.raw.read_memory(addr, base)
	if err != nil || uint64(len(header)) < base {
		return 0, fmt.Errorf("truncated type header")
	}
	rtype, _, err := parseRtypeGeneric(header, version, is64bit, littleendian)
	if err != nil {
		return 0, err
	}

	var extra uint64
	switch kind := Kind(rtype.Kind & 0x1f); kind {
	case Array:
		base += 3 * ptrSize
	case Chan:
		base += 2 * ptrSize
	case Func:
		counts, err := e.raw.read_memory(addr+base, 4)
		if err != nil || len(counts) < 4 {
			return 0, fmt.Errorf("truncated function descriptor")
		}
		extra = (uint64(order.Uint16(counts)) + uint64(order.Uint16(counts[2:])&0x7fff)) * ptrSize
		base += ptrSize
	case Interface, Struct:
		// The methods or fields slice follows the package path pointer.
		count, err := e.ReadPointerSizeMem(addr+base+2*ptrSize, is64bit, littleendian)
		if err != nil {
			return 0, err
		}
		entrySize := uint64(8) // abi.Imethod is two int32 offsets.
		if kind == Struct {
			entrySize = 3 * ptrSize
		}
		if count > (1<<31-1)/entrySize {
			return 0, fmt.Errorf("invalid descriptor entry count")
		}
		extra = count * entrySize
		base += 4 * ptrSize
	case Map:
		base += 10*ptrSize + alignUp(4, ptrSize)
	case Pointer, Slice:
		base += ptrSize
	default:
		if kind == Invalid || kind > UnsafePointer {
			return 0, fmt.Errorf("invalid descriptor kind %d", kind)
		}
	}

	if rtype.Tflag&tflagUncommon != 0 {
		// UncommonType is 16 bytes. Mcount at byte 4 counts 16-byte Method entries.
		header, err := e.raw.read_memory(addr+base, 16)
		if err != nil || len(header) < 16 {
			return 0, fmt.Errorf("truncated uncommon type")
		}
		extra += uint64(order.Uint16(header[4:])) * 16
		base += 16
	}
	return base + extra, nil
}

func (e *Entry) parseInlineITabs(version string, md *ModuleData, ptrSize uint64, is64bit, littleendian bool) ([]Type, error) {
	var types []Type
	err := e.walkInlineITabs(version, md, ptrSize, is64bit, littleendian, func(addr uint64) error {
		types = append(types, e.parseITab(version, md, addr, ptrSize, is64bit, littleendian)...)
		return nil
	})
	if err != nil {
		return nil, err
	}
	return types, nil
}

func (e *Entry) walkInlineITabs(version string, md *ModuleData, ptrSize uint64, is64bit, littleendian bool, visit func(uint64) error) error {
	if md.Types > md.ETypes || md.Itaboffset > md.ETypes-md.Types ||
		md.Itabsize > md.ETypes-md.Types-md.Itaboffset {
		return fmt.Errorf("invalid itab range")
	}

	layout := getRtypeLayout(version)
	if layout == nil {
		return fmt.Errorf("unknown runtime version: %s", version)
	}
	typeSize := uint64(layout.BaseSize32)
	if is64bit {
		typeSize = uint64(layout.BaseSize64)
	}
	start := md.Types + md.Itaboffset
	funOffset := alignUp(2*ptrSize+4, ptrSize)
	for offset := uint64(0); offset < md.Itabsize; {
		addr := start + offset
		remaining := md.Itabsize - offset
		if remaining < funOffset+ptrSize {
			return fmt.Errorf("truncated itab at %#x", addr)
		}

		fun, err := e.ReadPointerSizeMem(addr+funOffset, is64bit, littleendian)
		if err != nil {
			return err
		}
		count := uint64(1)
		if fun != 0 {
			inter, err := e.ReadPointerSizeMem(addr, is64bit, littleendian)
			if err != nil {
				return err
			}
			count, err = e.ReadPointerSizeMem(inter+typeSize+2*ptrSize, is64bit, littleendian)
			if err != nil {
				return err
			}
			if count == 0 || count > (remaining-funOffset)/ptrSize {
				return fmt.Errorf("invalid method count for itab at %#x", addr)
			}
		}
		if err := visit(addr); err != nil {
			return err
		}
		offset += funOffset + count*ptrSize
	}
	return nil
}
