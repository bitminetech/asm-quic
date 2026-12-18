import Expected.QuicOnStreamWriteARM64Program
namespace Quic.OnStreamWrite.ARM64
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

theorem decode_aa0103f3 :
    Arm64.decode 0xaa0103f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_aa0003f7 :
    Arm64.decode 0xaa0003f7 = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_91004001 :
    Arm64.decode 0x91004001 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 16 false) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_910103e2 :
    Arm64.decode 0x910103e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) := rfl

theorem decode_97ffd32a :
    Arm64.decode 0x97ffd32a = some (.bl (-45912)) := rfl

theorem decode_f94023e0 :
    Arm64.decode 0xf94023e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64)) := rfl

theorem decode_b40006c0 :
    Arm64.decode 0xb40006c0 = some (.cbz .W64 false (.gpr 0) 216) := rfl

theorem decode_8b000274 :
    Arm64.decode 0x8b000274 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 0) .LSL 0) := rfl

theorem decode_f9401a89 :
    Arm64.decode 0xf9401a89 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48)) := rfl

theorem decode_d281020a :
    Arm64.decode 0xd281020a = some (.moveWide .W64 .MOVZ (.gpr 10) 2064 0) := rfl

theorem decode_ea0a013f :
    Arm64.decode 0xea0a013f = some (.logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_54000621 :
    Arm64.decode 0x54000621 = some (.bCond .NE 196) := rfl

theorem decode_f9400ef8 :
    Arm64.decode 0xf9400ef8 = some (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 24)) := rfl

theorem decode_b40005f8 :
    Arm64.decode 0xb40005f8 = some (.cbz .W64 false (.gpr 24) 188) := rfl

theorem decode_f9403289 :
    Arm64.decode 0xf9403289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 96)) := rfl

theorem decode_92f8000b :
    Arm64.decode 0x92f8000b = some (.moveWide .W64 .MOVN (.gpr 11) 49152 48) := rfl

theorem decode_cb09016b :
    Arm64.decode 0xcb09016b = some (.addSubShift .W64 .SUB (.gpr 11) (.gpr 11) (.gpr 9) .LSL 0) := rfl

theorem decode_eb0b031f :
    Arm64.decode 0xeb0b031f = some (.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 11) .LSL 0) := rfl

theorem decode_540004a8 :
    Arm64.decode 0x540004a8 = some (.bCond .HI 148) := rfl

theorem decode_f9402e8a :
    Arm64.decode 0xf9402e8a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 88)) := rfl

theorem decode_cb0a0129 :
    Arm64.decode 0xcb0a0129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_8b180129 :
    Arm64.decode 0x8b180129 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 24) .LSL 0) := rfl

theorem decode_f9404a6a :
    Arm64.decode 0xf9404a6a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 144)) := rfl

theorem decode_eb0a013f :
    Arm64.decode 0xeb0a013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_540003e8 :
    Arm64.decode 0x540003e8 = some (.bCond .HI 124) := rfl

theorem decode_91004300 :
    Arm64.decode 0x91004300 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 16 false) := rfl

theorem decode_f9002be0 :
    Arm64.decode 0xf9002be0 = some (.str .X64 (.gpr 0) (.Offset .sp 80)) := rfl

theorem decode_910143e1 :
    Arm64.decode 0x910143e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 80 false) := rfl

theorem decode_910163e2 :
    Arm64.decode 0x910163e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 88 false) := rfl

theorem decode_97ffd1d4 :
    Arm64.decode 0x97ffd1d4 = some (.bl (-47280)) := rfl

theorem decode_f9402fe0 :
    Arm64.decode 0xf9402fe0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 88)) := rfl

theorem decode_b40002e0 :
    Arm64.decode 0xb40002e0 = some (.cbz .W64 false (.gpr 0) 92) := rfl

theorem decode_aa0003f5 :
    Arm64.decode 0xaa0003f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_8b150276 :
    Arm64.decode 0x8b150276 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 19) (.gpr 21) .LSL 0) := rfl

theorem decode_f90002df :
    Arm64.decode 0xf90002df = some (.str .X64 .xzr (.Offset (.gpr 22) 0)) := rfl

theorem decode_f90006d8 :
    Arm64.decode 0xf90006d8 = some (.str .X64 (.gpr 24) (.Offset (.gpr 22) 8)) := rfl

theorem decode_910042c0 :
    Arm64.decode 0x910042c0 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 16 false) := rfl

theorem decode_910082e1 :
    Arm64.decode 0x910082e1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 32 false) := rfl

theorem decode_f9002bf8 :
    Arm64.decode 0xf9002bf8 = some (.str .X64 (.gpr 24) (.Offset .sp 80)) := rfl

theorem decode_910143e2 :
    Arm64.decode 0x910143e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 80 false) := rfl

theorem decode_97ffd199 :
    Arm64.decode 0x97ffd199 = some (.bl (-47516)) := rfl

theorem decode_f9402a89 :
    Arm64.decode 0xf9402a89 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 80)) := rfl

theorem decode_b4000089 :
    Arm64.decode 0xb4000089 = some (.cbz .W64 false (.gpr 9) 16) := rfl

theorem decode_8b090269 :
    Arm64.decode 0x8b090269 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_f9000135 :
    Arm64.decode 0xf9000135 = some (.str .X64 (.gpr 21) (.Offset (.gpr 9) 0)) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_f9002695 :
    Arm64.decode 0xf9002695 = some (.str .X64 (.gpr 21) (.Offset (.gpr 20) 72)) := rfl

theorem decode_f9002e89 :
    Arm64.decode 0xf9002e89 = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 88)) := rfl

theorem decode_f9002a95 :
    Arm64.decode 0xf9002a95 = some (.str .X64 (.gpr 21) (.Offset (.gpr 20) 80)) := rfl

theorem decode_f9003289 :
    Arm64.decode 0xf9003289 = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 96)) := rfl

theorem decode_14000006 :
    Arm64.decode 0x14000006 = some (.b 24) := rfl

theorem decode_910103e1 :
    Arm64.decode 0x910103e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) := rfl

theorem decode_910123e2 :
    Arm64.decode 0x910123e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) := rfl

theorem decode_f900005f :
    Arm64.decode 0xf900005f = some (.str .X64 .xzr (.Offset (.gpr 2) 0)) := rfl

theorem decode_9400003f :
    Arm64.decode 0x9400003f = some (.bl 252) := rfl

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

end Quic.OnStreamWrite.ARM64
