import Expected.QuicStreamFreeARM64Engine
namespace Quic.StreamFree.ARM64
open Arm64

theorem decode_a9b87bfd :
    Arm64.decode 0xa9b87bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))) := rfl

theorem decode_910003fd :
    Arm64.decode 0x910003fd = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := rfl

theorem decode_a90153f3 :
    Arm64.decode 0xa90153f3 = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := rfl

theorem decode_a9025bf5 :
    Arm64.decode 0xa9025bf5 = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := rfl

theorem decode_a90363f7 :
    Arm64.decode 0xa90363f7 = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := rfl

theorem decode_a9046bf9 :
    Arm64.decode 0xa9046bf9 = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := rfl

theorem decode_a90573fb :
    Arm64.decode 0xa90573fb = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := rfl

theorem decode_aa0003fb :
    Arm64.decode 0xaa0003fb = some (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f9400034 :
    Arm64.decode 0xf9400034 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) := rfl

theorem decode_8b140374 :
    Arm64.decode 0x8b140374 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 27) (.gpr 20) .LSL 0) := rfl

theorem decode_91002281 :
    Arm64.decode 0x91002281 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 8 false) := rfl

theorem decode_910e4360 :
    Arm64.decode 0x910e4360 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 912 false) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97ffd43f :
    Arm64.decode 0x97ffd43f = some (.bl (-44804)) := rfl

theorem decode_f94037e0 :
    Arm64.decode 0xf94037e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := rfl

theorem decode_8b000360 :
    Arm64.decode 0x8b000360 = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0) := rfl

theorem decode_aa0003f5 :
    Arm64.decode 0xaa0003f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f9402680 :
    Arm64.decode 0xf9402680 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 72)) := rfl

theorem decode_b4000120 :
    Arm64.decode 0xb4000120 = some (.cbz .W64 false (.gpr 0) 36) := rfl

theorem decode_8b000369 :
    Arm64.decode 0x8b000369 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 0) .LSL 0) := rfl

theorem decode_f9400129 :
    Arm64.decode 0xf9400129 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0)) := rfl

theorem decode_f9002689 :
    Arm64.decode 0xf9002689 = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 72)) := rfl

theorem decode_f9003be0 :
    Arm64.decode 0xf9003be0 = some (.str .X64 (.gpr 0) (.Offset .sp 112)) := rfl

theorem decode_9101c3e1 :
    Arm64.decode 0x9101c3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false) := rfl

theorem decode_aa1b03e0 :
    Arm64.decode 0xaa1b03e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0) := rfl

theorem decode_97ffd2cb :
    Arm64.decode 0x97ffd2cb = some (.bl (-46292)) := rfl

theorem decode_17fffff7 :
    Arm64.decode 0x17fffff7 = some (.b (-36)) := rfl

theorem decode_f9409a80 :
    Arm64.decode 0xf9409a80 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 304)) := rfl

theorem decode_f9009a89 :
    Arm64.decode 0xf9009a89 = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 304)) := rfl

theorem decode_97ffd2c1 :
    Arm64.decode 0x97ffd2c1 = some (.bl (-46332)) := rfl

theorem decode_cb1b0289 :
    Arm64.decode 0xcb1b0289 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 20) (.gpr 27) .LSL 0) := rfl

theorem decode_f90033e9 :
    Arm64.decode 0xf90033e9 = some (.str .X64 (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_910e8360 :
    Arm64.decode 0x910e8360 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_97ffd432 :
    Arm64.decode 0x97ffd432 = some (.bl (-44856)) := rfl

theorem decode_f94037f6 :
    Arm64.decode 0xf94037f6 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset .sp 104)) := rfl

theorem decode_f94446a9 :
    Arm64.decode 0xf94446a9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2184)) := rfl

theorem decode_eb16013f :
    Arm64.decode 0xeb16013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 22) .LSL 0) := rfl

theorem decode_54000081 :
    Arm64.decode 0x54000081 = some (.bCond .NE 16) := rfl

theorem decode_f9400e8a :
    Arm64.decode 0xf9400e8a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 24)) := rfl

theorem decode_f90446aa :
    Arm64.decode 0xf90446aa = some (.str .X64 (.gpr 10) (.Offset (.gpr 21) 2184)) := rfl

theorem decode_14000010 :
    Arm64.decode 0x14000010 = some (.b 64) := rfl

theorem decode_b100053f :
    Arm64.decode 0xb100053f = some (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) := rfl

theorem decode_540001c0 :
    Arm64.decode 0x540001c0 = some (.bCond .EQ 56) := rfl

theorem decode_aa0903e0 :
    Arm64.decode 0xaa0903e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 9) .LSL 0) := rfl

theorem decode_f90033e0 :
    Arm64.decode 0xf90033e0 = some (.str .X64 (.gpr 0) (.Offset .sp 96)) := rfl

theorem decode_97ffd41b :
    Arm64.decode 0x97ffd41b = some (.bl (-44948)) := rfl

theorem decode_f9400c09 :
    Arm64.decode 0xf9400c09 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 24)) := rfl

theorem decode_54fffe81 :
    Arm64.decode 0x54fffe81 = some (.bCond .NE (-48)) := rfl

theorem decode_f9000c0a :
    Arm64.decode 0xf9000c0a = some (.str .X64 (.gpr 10) (.Offset (.gpr 0) 24)) := rfl

theorem decode_b900069f :
    Arm64.decode 0xb900069f = some (.str .W32 .xzr (.Offset (.gpr 20) 4)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_a94573fb :
    Arm64.decode 0xa94573fb = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := rfl

theorem decode_a9446bf9 :
    Arm64.decode 0xa9446bf9 = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := rfl

theorem decode_a94363f7 :
    Arm64.decode 0xa94363f7 = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := rfl

theorem decode_a9425bf5 :
    Arm64.decode 0xa9425bf5 = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := rfl

theorem decode_a94153f3 :
    Arm64.decode 0xa94153f3 = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := rfl

theorem decode_a8c87bfd :
    Arm64.decode 0xa8c87bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.StreamFree.ARM64
