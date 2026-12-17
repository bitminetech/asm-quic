import Expected.QuicStreamNewARM64Program
namespace Quic.StreamNew.ARM64
open Arm64

theorem decode_a9b97bfd :
    Arm64.decode 0xa9b97bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := rfl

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

theorem decode_aa0103f5 :
    Arm64.decode 0xaa0103f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_f941d369 :
    Arm64.decode 0xf941d369 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 928)) := rfl

theorem decode_8b090376 :
    Arm64.decode 0x8b090376 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 27) (.gpr 9) .LSL 0) := rfl

theorem decode_aa1603e0 :
    Arm64.decode 0xaa1603e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_910ea361 :
    Arm64.decode 0x910ea361 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 27) 936 false) := rfl

theorem decode_d2802c09 :
    Arm64.decode 0xd2802c09 = some (.moveWide .W64 .MOVZ (.gpr 9) 352 0) := rfl

theorem decode_f90033e9 :
    Arm64.decode 0xf90033e9 = some (.str .X64 (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_910183e2 :
    Arm64.decode 0x910183e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := rfl

theorem decode_9101a3e3 :
    Arm64.decode 0x9101a3e3 = some (.addSubImm .W64 .ADD (.gpr 3) .sp 104 false) := rfl

theorem decode_97ffd49b :
    Arm64.decode 0x97ffd49b = some (.bl (-44436)) := rfl

theorem decode_b5000500 :
    Arm64.decode 0xb5000500 = some (.cbz .W64 true (.gpr 0) 160) := rfl

theorem decode_f94002b3 :
    Arm64.decode 0xf94002b3 = some (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 21) 0)) := rfl

theorem decode_8b130373 :
    Arm64.decode 0x8b130373 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0) := rfl

theorem decode_f94037e9 :
    Arm64.decode 0xf94037e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 104)) := rfl

theorem decode_8b0902d6 :
    Arm64.decode 0x8b0902d6 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) (.gpr 9) .LSL 0) := rfl

theorem decode_cb1b0269 :
    Arm64.decode 0xcb1b0269 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0) := rfl

theorem decode_910e4360 :
    Arm64.decode 0x910e4360 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 912 false) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97ffd468 :
    Arm64.decode 0x97ffd468 = some (.bl (-44640)) := rfl

theorem decode_f94037e0 :
    Arm64.decode 0xf94037e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := rfl

theorem decode_f90006c0 :
    Arm64.decode 0xf90006c0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 22) 8)) := rfl

theorem decode_b9400269 :
    Arm64.decode 0xb9400269 = some (.ldr .W32 .W32 false (.gpr 9) (.Offset (.gpr 19) 0)) := rfl

theorem decode_f9000ac9 :
    Arm64.decode 0xf9000ac9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 16)) := rfl

theorem decode_a940aab4 :
    Arm64.decode 0xa940aab4 = some (.ldp .W64 false (.gpr 20) (.gpr 10) (.Offset (.gpr 21) 8)) := rfl

theorem decode_a9022ad4 :
    Arm64.decode 0xa9022ad4 = some (.stp .W64 (.gpr 20) (.gpr 10) (.Offset (.gpr 22) 32)) := rfl

theorem decode_b100069f :
    Arm64.decode 0xb100069f = some (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) := rfl

theorem decode_9a9f17f5 :
    Arm64.decode 0x9a9f17f5 = some (.condSelect .W64 .CSINC (.gpr 21) .xzr .xzr .NE) := rfl

theorem decode_b27f02a9 :
    Arm64.decode 0xb27f02a9 = some (.logicalImm .W64 .ORR (.gpr 9) (.gpr 21) 2) := rfl

theorem decode_f9001ac9 :
    Arm64.decode 0xf9001ac9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 48)) := rfl

theorem decode_92800009 :
    Arm64.decode 0x92800009 = some (.moveWide .W64 .MOVN (.gpr 9) 0 0) := rfl

theorem decode_f900a6c9 :
    Arm64.decode 0xf900a6c9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 328)) := rfl

theorem decode_f9404369 :
    Arm64.decode 0xf9404369 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 128)) := rfl

theorem decode_f900aac9 :
    Arm64.decode 0xf900aac9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 336)) := rfl

theorem decode_f9440a69 :
    Arm64.decode 0xf9440a69 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2064)) := rfl

theorem decode_f9440e6a :
    Arm64.decode 0xf9440e6a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2072)) := rfl

theorem decode_9a890149 :
    Arm64.decode 0x9a890149 = some (.condSelect .W64 .CSEL (.gpr 9) (.gpr 10) (.gpr 9) .EQ) := rfl

theorem decode_f9003ec9 :
    Arm64.decode 0xf9003ec9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 120)) := rfl

theorem decode_f9444669 :
    Arm64.decode 0xf9444669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2184)) := rfl

theorem decode_f9000ec9 :
    Arm64.decode 0xf9000ec9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 24)) := rfl

theorem decode_cb1b02c9 :
    Arm64.decode 0xcb1b02c9 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 27) .LSL 0) := rfl

theorem decode_910e8360 :
    Arm64.decode 0x910e8360 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false) := rfl

theorem decode_97ffd46a :
    Arm64.decode 0x97ffd46a = some (.bl (-44632)) := rfl

theorem decode_f9044660 :
    Arm64.decode 0xf9044660 = some (.str .X64 (.gpr 0) (.Offset (.gpr 19) 2184)) := rfl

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

theorem decode_a8c77bfd :
    Arm64.decode 0xa8c77bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.StreamNew.ARM64
