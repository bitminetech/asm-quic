import Expected.QuicTPWriteARM64Program
namespace Quic.TPWrite.ARM64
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

theorem decode_d10103ff :
    Arm64.decode 0xd10103ff = some (.addSubImm .W64 .SUB .sp .sp 64 false) := rfl

theorem decode_aa0003f4 :
    Arm64.decode 0xaa0003f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0103f3 :
    Arm64.decode 0xaa0103f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_aa0203f5 :
    Arm64.decode 0xaa0203f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_91002040 :
    Arm64.decode 0x91002040 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 2) 8 false) := rfl

theorem decode_d2800229 :
    Arm64.decode 0xd2800229 = some (.moveWide .W64 .MOVZ (.gpr 9) 17 0) := rfl

theorem decode_f9000be9 :
    Arm64.decode 0xf9000be9 = some (.str .X64 (.gpr 9) (.Offset .sp 16)) := rfl

theorem decode_d2800021 :
    Arm64.decode 0xd2800021 = some (.moveWide .W64 .MOVZ (.gpr 1) 1 0) := rfl

theorem decode_f9402a82 :
    Arm64.decode 0xf9402a82 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 80)) := rfl

theorem decode_f9000fe0 :
    Arm64.decode 0xf9000fe0 = some (.str .X64 (.gpr 0) (.Offset .sp 24)) := rfl

theorem decode_a9000be1 :
    Arm64.decode 0xa9000be1 = some (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)) := rfl

theorem decode_910003e0 :
    Arm64.decode 0x910003e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := rfl

theorem decode_910023e1 :
    Arm64.decode 0x910023e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false) := rfl

theorem decode_910043e2 :
    Arm64.decode 0x910043e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) := rfl

theorem decode_910083e3 :
    Arm64.decode 0x910083e3 = some (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false) := rfl

theorem decode_97ffff88 :
    Arm64.decode 0x97ffff88 = some (.bl (-480)) := rfl

theorem decode_b4000040 :
    Arm64.decode 0xb4000040 = some (.cbz .W64 false (.gpr 0) 8) := rfl

theorem decode_d4200000 :
    Arm64.decode 0xd4200000 = some (.system true 0) := rfl

theorem decode_f9400fe0 :
    Arm64.decode 0xf9400fe0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)) := rfl

theorem decode_9100a3e1 :
    Arm64.decode 0x9100a3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false) := rfl

theorem decode_f94013e2 :
    Arm64.decode 0xf94013e2 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)) := rfl

theorem decode_b40000a2 :
    Arm64.decode 0xb40000a2 = some (.cbz .W64 false (.gpr 2) 20) := rfl

theorem decode_38401423 :
    Arm64.decode 0x38401423 = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := rfl

theorem decode_38001403 :
    Arm64.decode 0x38001403 = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_f1000442 :
    Arm64.decode 0xf1000442 = some (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false) := rfl

theorem decode_54ffffa1 :
    Arm64.decode 0x54ffffa1 = some (.bCond .NE (-12)) := rfl

theorem decode_d2800061 :
    Arm64.decode 0xd2800061 = some (.moveWide .W64 .MOVZ (.gpr 1) 3 0) := rfl

theorem decode_d280b582 :
    Arm64.decode 0xd280b582 = some (.moveWide .W64 .MOVZ (.gpr 2) 1452 0) := rfl

theorem decode_97ffff75 :
    Arm64.decode 0x97ffff75 = some (.bl (-556)) := rfl

theorem decode_d2800081 :
    Arm64.decode 0xd2800081 = some (.moveWide .W64 .MOVZ (.gpr 1) 4 0) := rfl

theorem decode_f9403682 :
    Arm64.decode 0xf9403682 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 104)) := rfl

theorem decode_97ffff62 :
    Arm64.decode 0x97ffff62 = some (.bl (-632)) := rfl

theorem decode_d28000a1 :
    Arm64.decode 0xd28000a1 = some (.moveWide .W64 .MOVZ (.gpr 1) 5 0) := rfl

theorem decode_f9403a82 :
    Arm64.decode 0xf9403a82 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 112)) := rfl

theorem decode_97ffff4f :
    Arm64.decode 0x97ffff4f = some (.bl (-708)) := rfl

theorem decode_d28000c1 :
    Arm64.decode 0xd28000c1 = some (.moveWide .W64 .MOVZ (.gpr 1) 6 0) := rfl

theorem decode_97ffff3c :
    Arm64.decode 0x97ffff3c = some (.bl (-784)) := rfl

theorem decode_d2800101 :
    Arm64.decode 0xd2800101 = some (.moveWide .W64 .MOVZ (.gpr 1) 8 0) := rfl

theorem decode_f9403e82 :
    Arm64.decode 0xf9403e82 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 120)) := rfl

theorem decode_97ffff29 :
    Arm64.decode 0x97ffff29 = some (.bl (-860)) := rfl

theorem decode_52800189 :
    Arm64.decode 0x52800189 = some (.moveWide .W32 .MOVZ (.gpr 9) 12 0) := rfl

theorem decode_38001409 :
    Arm64.decode 0x38001409 = some (.str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_3800141f :
    Arm64.decode 0x3800141f = some (.str .B8 .xzr (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_528001e9 :
    Arm64.decode 0x528001e9 = some (.moveWide .W32 .MOVZ (.gpr 9) 15 0) := rfl

theorem decode_52800109 :
    Arm64.decode 0x52800109 = some (.moveWide .W32 .MOVZ (.gpr 9) 8 0) := rfl

theorem decode_91018261 :
    Arm64.decode 0x91018261 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 96 false) := rfl

theorem decode_d2800102 :
    Arm64.decode 0xd2800102 = some (.moveWide .W64 .MOVZ (.gpr 2) 8 0) := rfl

theorem decode_f9400a69 :
    Arm64.decode 0xf9400a69 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) := rfl

theorem decode_b4000149 :
    Arm64.decode 0xb4000149 = some (.cbz .W64 false (.gpr 9) 40) := rfl

theorem decode_f9407662 :
    Arm64.decode 0xf9407662 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 232)) := rfl

theorem decode_38001402 :
    Arm64.decode 0x38001402 = some (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_9103c261 :
    Arm64.decode 0x9103c261 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 240 false) := rfl

theorem decode_cb150000 :
    Arm64.decode 0xcb150000 = some (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 21) .LSL 0) := rfl

theorem decode_d1002000 :
    Arm64.decode 0xd1002000 = some (.addSubImm .W64 .SUB (.gpr 0) (.gpr 0) 8 false) := rfl

theorem decode_f90002a0 :
    Arm64.decode 0xf90002a0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 21) 0)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_910103ff :
    Arm64.decode 0x910103ff = some (.addSubImm .W64 .ADD .sp .sp 64 false) := rfl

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

end Quic.TPWrite.ARM64
