import Expected.QuicFrameCloseARM64Program
namespace Quic.FrameClose.ARM64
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

theorem decode_aa0203f3 :
    Arm64.decode 0xaa0203f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_aa0303f4 :
    Arm64.decode 0xaa0303f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 3) .LSL 0) := rfl

theorem decode_aa0103f5 :
    Arm64.decode 0xaa0103f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_910103e2 :
    Arm64.decode 0x910103e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) := rfl

theorem decode_97fffe8b :
    Arm64.decode 0x97fffe8b = some (.bl (-1492)) := rfl

theorem decode_b5000260 :
    Arm64.decode 0xb5000260 = some (.cbz .W64 true (.gpr 0) 76) := rfl

theorem decode_f94006a9 :
    Arm64.decode 0xf94006a9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 8)) := rfl

theorem decode_f9402fea :
    Arm64.decode 0xf9402fea = some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 88)) := rfl

theorem decode_cb0a0129 :
    Arm64.decode 0xcb0a0129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_f9402bea :
    Arm64.decode 0xf9402bea = some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 80)) := rfl

theorem decode_eb0a013f :
    Arm64.decode 0xeb0a013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_54000183 :
    Arm64.decode 0x54000183 = some (.bCond .CC 48) := rfl

theorem decode_d2800049 :
    Arm64.decode 0xd2800049 = some (.moveWide .W64 .MOVZ (.gpr 9) 2 0) := rfl

theorem decode_f9002e69 :
    Arm64.decode 0xf9002e69 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 88)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_aa1403e1 :
    Arm64.decode 0xaa1403e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_f9400aa9 :
    Arm64.decode 0xf9400aa9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 16)) := rfl

theorem decode_f100713f :
    Arm64.decode 0xf100713f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 28 false) := rfl

theorem decode_54000040 :
    Arm64.decode 0x54000040 = some (.bCond .EQ 8) := rfl

theorem decode_910123e2 :
    Arm64.decode 0x910123e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) := rfl

theorem decode_97ffeb72 :
    Arm64.decode 0x97ffeb72 = some (.bl (-21048)) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_d2800040 :
    Arm64.decode 0xd2800040 = some (.moveWide .W64 .MOVZ (.gpr 0) 2 0) := rfl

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

end Quic.FrameClose.ARM64
