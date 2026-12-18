import Expected.QuicOnStopSendingARM64Program
namespace Quic.OnStopSending.ARM64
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

theorem decode_aa0203f4 :
    Arm64.decode 0xaa0203f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_f9400835 :
    Arm64.decode 0xf9400835 = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 1) 16)) := rfl

theorem decode_97fffeb0 :
    Arm64.decode 0x97fffeb0 = some (.bl (-1344)) := rfl

theorem decode_f9400689 :
    Arm64.decode 0xf9400689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := rfl

theorem decode_b4000209 :
    Arm64.decode 0xb4000209 = some (.cbz .W64 false (.gpr 9) 64) := rfl

theorem decode_8b09026a :
    Arm64.decode 0x8b09026a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_f9401949 :
    Arm64.decode 0xf9401949 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 48)) := rfl

theorem decode_f275013f :
    Arm64.decode 0xf275013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 2048) := rfl

theorem decode_54000181 :
    Arm64.decode 0x54000181 = some (.bCond .NE 48) := rfl

theorem decode_f9001d55 :
    Arm64.decode 0xf9001d55 = some (.str .X64 (.gpr 21) (.Offset (.gpr 10) 56)) := rfl

theorem decode_f9002155 :
    Arm64.decode 0xf9002155 = some (.str .X64 (.gpr 21) (.Offset (.gpr 10) 64)) := rfl

theorem decode_d281400b :
    Arm64.decode 0xd281400b = some (.moveWide .W64 .MOVZ (.gpr 11) 2560 0) := rfl

theorem decode_aa0b0129 :
    Arm64.decode 0xaa0b0129 = some (.logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) := rfl

theorem decode_f272013f :
    Arm64.decode 0xf272013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 16384) := rfl

theorem decode_54000041 :
    Arm64.decode 0x54000041 = some (.bCond .NE 8) := rfl

theorem decode_b27d0129 :
    Arm64.decode 0xb27d0129 = some (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 8) := rfl

theorem decode_f9001949 :
    Arm64.decode 0xf9001949 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 48)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_91002281 :
    Arm64.decode 0x91002281 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 8 false) := rfl

theorem decode_97fffd4b :
    Arm64.decode 0x97fffd4b = some (.bl (-2772)) := rfl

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

end Quic.OnStopSending.ARM64
