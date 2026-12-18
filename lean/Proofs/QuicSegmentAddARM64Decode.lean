import Expected.QuicSegmentAddARM64Program
namespace Quic.SegmentAdd.ARM64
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

theorem decode_aa0303f3 :
    Arm64.decode 0xaa0303f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 3) .LSL 0) := rfl

theorem decode_a9405429 :
    Arm64.decode 0xa9405429 = some (.ldp .W64 false (.gpr 9) (.gpr 21) (.Offset (.gpr 1) 0)) := rfl

theorem decode_a9412837 :
    Arm64.decode 0xa9412837 = some (.ldp .W64 false (.gpr 23) (.gpr 10) (.Offset (.gpr 1) 16)) := rfl

theorem decode_8b0a0056 :
    Arm64.decode 0x8b0a0056 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 2) (.gpr 10) .LSL 0) := rfl

theorem decode_8b090378 :
    Arm64.decode 0x8b090378 = some (.addSubShift .W64 .ADD (.gpr 24) (.gpr 27) (.gpr 9) .LSL 0) := rfl

theorem decode_9104c318 :
    Arm64.decode 0x9104c318 = some (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 304 false) := rfl

theorem decode_eb1702bf :
    Arm64.decode 0xeb1702bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 23) .LSL 0) := rfl

theorem decode_54000622 :
    Arm64.decode 0x54000622 = some (.bCond .CS 196) := rfl

theorem decode_f9400319 :
    Arm64.decode 0xf9400319 = some (.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 24) 0)) := rfl

theorem decode_b4000279 :
    Arm64.decode 0xb4000279 = some (.cbz .W64 false (.gpr 25) 76) := rfl

theorem decode_8b190369 :
    Arm64.decode 0x8b190369 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 25) .LSL 0) := rfl

theorem decode_f940052a :
    Arm64.decode 0xf940052a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 8)) := rfl

theorem decode_f940092b :
    Arm64.decode 0xf940092b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 16)) := rfl

theorem decode_8b0b014b :
    Arm64.decode 0x8b0b014b = some (.addSubShift .W64 .ADD (.gpr 11) (.gpr 10) (.gpr 11) .LSL 0) := rfl

theorem decode_eb0b02bf :
    Arm64.decode 0xeb0b02bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 11) .LSL 0) := rfl

theorem decode_54000102 :
    Arm64.decode 0x54000102 = some (.bCond .CS 32) := rfl

theorem decode_eb0a02bf :
    Arm64.decode 0xeb0a02bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 10) .LSL 0) := rfl

theorem decode_54000103 :
    Arm64.decode 0x54000103 = some (.bCond .CC 32) := rfl

theorem decode_eb17017f :
    Arm64.decode 0xeb17017f = some (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) := rfl

theorem decode_540004a2 :
    Arm64.decode 0x540004a2 = some (.bCond .CS 148) := rfl

theorem decode_cb15016c :
    Arm64.decode 0xcb15016c = some (.addSubShift .W64 .SUB (.gpr 12) (.gpr 11) (.gpr 21) .LSL 0) := rfl

theorem decode_8b0c02d6 :
    Arm64.decode 0x8b0c02d6 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) (.gpr 12) .LSL 0) := rfl

theorem decode_aa0b03f5 :
    Arm64.decode 0xaa0b03f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 11) .LSL 0) := rfl

theorem decode_aa0903f8 :
    Arm64.decode 0xaa0903f8 = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 9) .LSL 0) := rfl

theorem decode_17ffffee :
    Arm64.decode 0x17ffffee = some (.b (-72)) := rfl

theorem decode_eb0a02ff :
    Arm64.decode 0xeb0a02ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0) := rfl

theorem decode_9a8a32fa :
    Arm64.decode 0x9a8a32fa = some (.condSelect .W64 .CSEL (.gpr 26) (.gpr 23) (.gpr 10) .CC) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_aa1703fa :
    Arm64.decode 0xaa1703fa = some (.logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 23) .LSL 0) := rfl

theorem decode_cb150340 :
    Arm64.decode 0xcb150340 = some (.addSubShift .W64 .SUB (.gpr 0) (.gpr 26) (.gpr 21) .LSL 0) := rfl

theorem decode_91006000 :
    Arm64.decode 0x91006000 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false) := rfl

theorem decode_f90033e0 :
    Arm64.decode 0xf90033e0 = some (.str .X64 (.gpr 0) (.Offset .sp 96)) := rfl

theorem decode_aa1b03e0 :
    Arm64.decode 0xaa1b03e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97ffcf2d :
    Arm64.decode 0x97ffcf2d = some (.bl (-49996)) := rfl

theorem decode_f94037e0 :
    Arm64.decode 0xf94037e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := rfl

theorem decode_b4000220 :
    Arm64.decode 0xb4000220 = some (.cbz .W64 false (.gpr 0) 68) := rfl

theorem decode_8b000369 :
    Arm64.decode 0x8b000369 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 0) .LSL 0) := rfl

theorem decode_f9000139 :
    Arm64.decode 0xf9000139 = some (.str .X64 (.gpr 25) (.Offset (.gpr 9) 0)) := rfl

theorem decode_f9000535 :
    Arm64.decode 0xf9000535 = some (.str .X64 (.gpr 21) (.Offset (.gpr 9) 8)) := rfl

theorem decode_cb15034a :
    Arm64.decode 0xcb15034a = some (.addSubShift .W64 .SUB (.gpr 10) (.gpr 26) (.gpr 21) .LSL 0) := rfl

theorem decode_f900092a :
    Arm64.decode 0xf900092a = some (.str .X64 (.gpr 10) (.Offset (.gpr 9) 16)) := rfl

theorem decode_f9000300 :
    Arm64.decode 0xf9000300 = some (.str .X64 (.gpr 0) (.Offset (.gpr 24) 0)) := rfl

theorem decode_91006129 :
    Arm64.decode 0x91006129 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false) := rfl

theorem decode_394002cb :
    Arm64.decode 0x394002cb = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 22) 0)) := rfl

theorem decode_3900012b :
    Arm64.decode 0x3900012b = some (.str .B8 (.gpr 11) (.Offset (.gpr 9) 0)) := rfl

theorem decode_910006d6 :
    Arm64.decode 0x910006d6 = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) := rfl

theorem decode_91000529 :
    Arm64.decode 0x91000529 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_d100054a :
    Arm64.decode 0xd100054a = some (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false) := rfl

theorem decode_b5ffff6a :
    Arm64.decode 0xb5ffff6a = some (.cbz .W64 true (.gpr 10) (-20)) := rfl

theorem decode_aa1a03f5 :
    Arm64.decode 0xaa1a03f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 26) .LSL 0) := rfl

theorem decode_17ffffd1 :
    Arm64.decode 0x17ffffd1 = some (.b (-188)) := rfl

theorem decode_d2800029 :
    Arm64.decode 0xd2800029 = some (.moveWide .W64 .MOVZ (.gpr 9) 1 0) := rfl

theorem decode_d2800009 :
    Arm64.decode 0xd2800009 = some (.moveWide .W64 .MOVZ (.gpr 9) 0 0) := rfl

theorem decode_f9000269 :
    Arm64.decode 0xf9000269 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) := rfl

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

end Quic.SegmentAdd.ARM64
