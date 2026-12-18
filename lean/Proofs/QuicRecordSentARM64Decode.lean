import Expected.QuicRecordSentARM64Program
namespace Quic.RecordSent.ARM64
open Arm64

theorem decode_a9ba7bfd :
    Arm64.decode 0xa9ba7bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := rfl

theorem decode_910003fd :
    Arm64.decode 0x910003fd = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := rfl

theorem decode_a90153f3 :
    Arm64.decode 0xa90153f3 = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := rfl

theorem decode_a9025bf5 :
    Arm64.decode 0xa9025bf5 = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := rfl

theorem decode_a90363f7 :
    Arm64.decode 0xa90363f7 = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := rfl

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0103f4 :
    Arm64.decode 0xaa0103f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_f9400289 :
    Arm64.decode 0xf9400289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := rfl

theorem decode_8b090275 :
    Arm64.decode 0x8b090275 = some (.addSubShift .W64 .ADD (.gpr 21) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_aa1503e0 :
    Arm64.decode 0xaa1503e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_9122a2a1 :
    Arm64.decode 0x9122a2a1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 2216 false) := rfl

theorem decode_910103e2 :
    Arm64.decode 0x910103e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) := rfl

theorem decode_97ffffe8 :
    Arm64.decode 0x97ffffe8 = some (.bl (-96)) := rfl

theorem decode_f94023e9 :
    Arm64.decode 0xf94023e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 64)) := rfl

theorem decode_8b09026a :
    Arm64.decode 0x8b09026a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_f94456a9 :
    Arm64.decode 0xf94456a9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2216)) := rfl

theorem decode_91000529 :
    Arm64.decode 0x91000529 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_f90456a9 :
    Arm64.decode 0xf90456a9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 2216)) := rfl

theorem decode_f9400689 :
    Arm64.decode 0xf9400689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := rfl

theorem decode_f9000149 :
    Arm64.decode 0xf9000149 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 0)) := rfl

theorem decode_f9406a69 :
    Arm64.decode 0xf9406a69 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 208)) := rfl

theorem decode_f9000549 :
    Arm64.decode 0xf9000549 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 8)) := rfl

theorem decode_f9400e96 :
    Arm64.decode 0xf9400e96 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 20) 24)) := rfl

theorem decode_f940128b :
    Arm64.decode 0xf940128b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 32)) := rfl

theorem decode_f9400a8c :
    Arm64.decode 0xf9400a8c = some (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 20) 16)) := rfl

theorem decode_f940168d :
    Arm64.decode 0xf940168d = some (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 20) 40)) := rfl

theorem decode_910006c9 :
    Arm64.decode 0x910006c9 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 22) 1 false) := rfl

theorem decode_8b0b2129 :
    Arm64.decode 0x8b0b2129 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 11) .LSL 8) := rfl

theorem decode_8b092189 :
    Arm64.decode 0x8b092189 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 12) (.gpr 9) .LSL 8) := rfl

theorem decode_8b0941a9 :
    Arm64.decode 0x8b0941a9 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 13) (.gpr 9) .LSL 16) := rfl

theorem decode_f9000949 :
    Arm64.decode 0xf9000949 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 16)) := rfl

theorem decode_91006140 :
    Arm64.decode 0x91006140 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 10) 24 false) := rfl

theorem decode_9100c281 :
    Arm64.decode 0x9100c281 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 48 false) := rfl

theorem decode_d37ced69 :
    Arm64.decode 0xd37ced69 = some (.bitfield .W64 .UBFM (.gpr 9) (.gpr 11) 60 59) := rfl

theorem decode_f90027e9 :
    Arm64.decode 0xf90027e9 = some (.str .X64 (.gpr 9) (.Offset .sp 72)) := rfl

theorem decode_910123e2 :
    Arm64.decode 0x910123e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) := rfl

theorem decode_97ffd744 :
    Arm64.decode 0x97ffd744 = some (.bl (-41712)) := rfl

theorem decode_f27e02df :
    Arm64.decode 0xf27e02df = some (.logicalImm .W64 .ANDS .xzr (.gpr 22) 4) := rfl

theorem decode_540000a0 :
    Arm64.decode 0x540000a0 = some (.bCond .EQ 20) := rfl

theorem decode_f9445aa9 :
    Arm64.decode 0xf9445aa9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2224)) := rfl

theorem decode_f940168a :
    Arm64.decode 0xf940168a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 40)) := rfl

theorem decode_8b0a0129 :
    Arm64.decode 0x8b0a0129 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_f9045aa9 :
    Arm64.decode 0xf9045aa9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 2224)) := rfl

theorem decode_f27f02df :
    Arm64.decode 0xf27f02df = some (.logicalImm .W64 .ANDS .xzr (.gpr 22) 2) := rfl

theorem decode_540001c0 :
    Arm64.decode 0x540001c0 = some (.bCond .EQ 56) := rfl

theorem decode_91004280 :
    Arm64.decode 0x91004280 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 16 false) := rfl

theorem decode_910103e1 :
    Arm64.decode 0x910103e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) := rfl

theorem decode_97fffdb9 :
    Arm64.decode 0x97fffdb9 = some (.bl (-2332)) := rfl

theorem decode_8b0902aa :
    Arm64.decode 0x8b0902aa = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 21) (.gpr 9) .LSL 0) := rfl

theorem decode_f940f549 :
    Arm64.decode 0xf940f549 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 488)) := rfl

theorem decode_f900f549 :
    Arm64.decode 0xf900f549 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 488)) := rfl

theorem decode_f9002149 :
    Arm64.decode 0xf9002149 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 64)) := rfl

theorem decode_91034261 :
    Arm64.decode 0x91034261 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 208 false) := rfl

theorem decode_94000337 :
    Arm64.decode 0x94000337 = some (.bl 3292) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_a94363f7 :
    Arm64.decode 0xa94363f7 = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := rfl

theorem decode_a9425bf5 :
    Arm64.decode 0xa9425bf5 = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := rfl

theorem decode_a94153f3 :
    Arm64.decode 0xa94153f3 = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := rfl

theorem decode_a8c67bfd :
    Arm64.decode 0xa8c67bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.RecordSent.ARM64
