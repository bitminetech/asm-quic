import Expected.QuicCertExtsARM64Program
namespace Quic.CertExts.ARM64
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

theorem decode_a9046bf9 :
    Arm64.decode 0xa9046bf9 = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := rfl

theorem decode_a90573fb :
    Arm64.decode 0xa90573fb = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := rfl

theorem decode_d113c3ff :
    Arm64.decode 0xd113c3ff = some (.addSubImm .W64 .SUB .sp .sp 1264 false) := rfl

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0203f7 :
    Arm64.decode 0xaa0203f7 = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_a9405035 :
    Arm64.decode 0xa9405035 = some (.ldp .W64 false (.gpr 21) (.gpr 20) (.Offset (.gpr 1) 0)) := rfl

theorem decode_f90017f4 :
    Arm64.decode 0xf90017f4 = some (.str .X64 (.gpr 20) (.Offset .sp 40)) := rfl

theorem decode_a9037fff :
    Arm64.decode 0xa9037fff = some (.stp .W64 .xzr .xzr (.Offset .sp 48)) := rfl

theorem decode_8b150295 :
    Arm64.decode 0x8b150295 = some (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 21) .LSL 0) := rfl

theorem decode_910183f8 :
    Arm64.decode 0x910183f8 = some (.addSubImm .W64 .ADD (.gpr 24) .sp 96 false) := rfl

theorem decode_cb1402a9 :
    Arm64.decode 0xcb1402a9 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 20) .LSL 0) := rfl

theorem decode_a90053e9 :
    Arm64.decode 0xa90053e9 = some (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_910003e1 :
    Arm64.decode 0x910003e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) := rfl

theorem decode_910043e2 :
    Arm64.decode 0x910043e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) := rfl

theorem decode_97fffcec :
    Arm64.decode 0x97fffcec = some (.bl (-3152)) := rfl

theorem decode_b5001420 :
    Arm64.decode 0xb5001420 = some (.cbz .W64 true (.gpr 0) 644) := rfl

theorem decode_a94113e3 :
    Arm64.decode 0xa94113e3 = some (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)) := rfl

theorem decode_f94013e5 :
    Arm64.decode 0xf94013e5 = some (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)) := rfl

theorem decode_8b040284 :
    Arm64.decode 0x8b040284 = some (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0) := rfl

theorem decode_8b050285 :
    Arm64.decode 0x8b050285 = some (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0) := rfl

theorem decode_f100c07f :
    Arm64.decode 0xf100c07f = some (.addSubImm .W64 .SUBS .xzr (.gpr 3) 48 false) := rfl

theorem decode_54001361 :
    Arm64.decode 0x54001361 = some (.bCond .NE 620) := rfl

theorem decode_eb1500bf :
    Arm64.decode 0xeb1500bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 21) .LSL 0) := rfl

theorem decode_54001321 :
    Arm64.decode 0x54001321 = some (.bCond .NE 612) := rfl

theorem decode_aa0403f4 :
    Arm64.decode 0xaa0403f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 4) .LSL 0) := rfl

theorem decode_eb15029f :
    Arm64.decode 0xeb15029f = some (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) := rfl

theorem decode_54001240 :
    Arm64.decode 0x54001240 = some (.bCond .EQ 584) := rfl

theorem decode_97fffcda :
    Arm64.decode 0x97fffcda = some (.bl (-3224)) := rfl

theorem decode_b50011e0 :
    Arm64.decode 0xb50011e0 = some (.cbz .W64 true (.gpr 0) 572) := rfl

theorem decode_54001121 :
    Arm64.decode 0x54001121 = some (.bCond .NE 548) := rfl

theorem decode_aa0503f6 :
    Arm64.decode 0xaa0503f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 5) .LSL 0) := rfl

theorem decode_cb1402c9 :
    Arm64.decode 0xcb1402c9 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 20) .LSL 0) := rfl

theorem decode_97fffccb :
    Arm64.decode 0x97fffccb = some (.bl (-3284)) := rfl

theorem decode_b5001000 :
    Arm64.decode 0xb5001000 = some (.cbz .W64 true (.gpr 0) 512) := rfl

theorem decode_f100187f :
    Arm64.decode 0xf100187f = some (.addSubImm .W64 .SUBS .xzr (.gpr 3) 6 false) := rfl

theorem decode_54000f41 :
    Arm64.decode 0x54000f41 = some (.bCond .NE 488) := rfl

theorem decode_aa0403f9 :
    Arm64.decode 0xaa0403f9 = some (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 4) .LSL 0) := rfl

theorem decode_cb0400ba :
    Arm64.decode 0xcb0400ba = some (.addSubShift .W64 .SUB (.gpr 26) (.gpr 5) (.gpr 4) .LSL 0) := rfl

theorem decode_b4000efa :
    Arm64.decode 0xb4000efa = some (.cbz .W64 false (.gpr 26) 476) := rfl

theorem decode_aa0503f4 :
    Arm64.decode 0xaa0503f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 5) .LSL 0) := rfl

theorem decode_aa1903e9 :
    Arm64.decode 0xaa1903e9 = some (.logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 25) .LSL 0) := rfl

theorem decode_d280000a :
    Arm64.decode 0xd280000a = some (.moveWide .W64 .MOVZ (.gpr 10) 0 0) := rfl

theorem decode_d280001c :
    Arm64.decode 0xd280001c = some (.moveWide .W64 .MOVZ (.gpr 28) 0 0) := rfl

theorem decode_38696a6b :
    Arm64.decode 0x38696a6b = some (.ldr .W32 .B8 false (.gpr 11) (.RegOffset (.gpr 19) (.gpr 9) .UXTX 0)) := rfl

theorem decode_3738006a :
    Arm64.decode 0x3738006a = some (.tbz .W32 true (.gpr 10) 7 12) := rfl

theorem decode_f102017f :
    Arm64.decode 0xf102017f = some (.addSubImm .W64 .SUBS .xzr (.gpr 11) 128 false) := rfl

theorem decode_54000de0 :
    Arm64.decode 0x54000de0 = some (.bCond .EQ 444) := rfl

theorem decode_d378df9c :
    Arm64.decode 0xd378df9c = some (.bitfield .W64 .UBFM (.gpr 28) (.gpr 28) 56 55) := rfl

theorem decode_aa0b039c :
    Arm64.decode 0xaa0b039c = some (.logicalShift .W64 .ORR (.gpr 28) (.gpr 28) (.gpr 11) .LSL 0) := rfl

theorem decode_aa0b03ea :
    Arm64.decode 0xaa0b03ea = some (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0) := rfl

theorem decode_91000529 :
    Arm64.decode 0x91000529 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_eb14013f :
    Arm64.decode 0xeb14013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0) := rfl

theorem decode_54fffee3 :
    Arm64.decode 0x54fffee3 = some (.bCond .CC (-36)) := rfl

theorem decode_37380d0a :
    Arm64.decode 0x37380d0a = some (.tbz .W32 true (.gpr 10) 7 416) := rfl

theorem decode_910183e9 :
    Arm64.decode 0x910183e9 = some (.addSubImm .W64 .ADD (.gpr 9) .sp 96 false) := rfl

theorem decode_eb18013f :
    Arm64.decode 0xeb18013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 24) .LSL 0) := rfl

theorem decode_54000220 :
    Arm64.decode 0x54000220 = some (.bCond .EQ 68) := rfl

theorem decode_7940012a :
    Arm64.decode 0x7940012a = some (.ldr .W32 .H16 false (.gpr 10) (.Offset (.gpr 9) 0)) := rfl

theorem decode_7940052b :
    Arm64.decode 0x7940052b = some (.ldr .W32 .H16 false (.gpr 11) (.Offset (.gpr 9) 2)) := rfl

theorem decode_91001129 :
    Arm64.decode 0x91001129 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 4 false) := rfl

theorem decode_eb1a017f :
    Arm64.decode 0xeb1a017f = some (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0) := rfl

theorem decode_54ffff41 :
    Arm64.decode 0x54ffff41 = some (.bCond .NE (-24)) := rfl

theorem decode_8b0a026a :
    Arm64.decode 0x8b0a026a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 10) .LSL 0) := rfl

theorem decode_8b19026b :
    Arm64.decode 0x8b19026b = some (.addSubShift .W64 .ADD (.gpr 11) (.gpr 19) (.gpr 25) .LSL 0) := rfl

theorem decode_d280000c :
    Arm64.decode 0xd280000c = some (.moveWide .W64 .MOVZ (.gpr 12) 0 0) := rfl

theorem decode_386c694d :
    Arm64.decode 0x386c694d = some (.ldr .W32 .B8 false (.gpr 13) (.RegOffset (.gpr 10) (.gpr 12) .UXTX 0)) := rfl

theorem decode_386c696e :
    Arm64.decode 0x386c696e = some (.ldr .W32 .B8 false (.gpr 14) (.RegOffset (.gpr 11) (.gpr 12) .UXTX 0)) := rfl

theorem decode_eb0e01bf :
    Arm64.decode 0xeb0e01bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) := rfl

theorem decode_54fffe61 :
    Arm64.decode 0x54fffe61 = some (.bCond .NE (-52)) := rfl

theorem decode_9100058c :
    Arm64.decode 0x9100058c = some (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 1 false) := rfl

theorem decode_eb1a019f :
    Arm64.decode 0xeb1a019f = some (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 26) .LSL 0) := rfl

theorem decode_54ffff43 :
    Arm64.decode 0x54ffff43 = some (.bCond .CC (-24)) := rfl

theorem decode_14000055 :
    Arm64.decode 0x14000055 = some (.b 340) := rfl

theorem decode_d280001b :
    Arm64.decode 0xd280001b = some (.moveWide .W64 .MOVZ (.gpr 27) 0 0) := rfl

theorem decode_97fffc98 :
    Arm64.decode 0x97fffc98 = some (.bl (-3488)) := rfl

theorem decode_b50009a0 :
    Arm64.decode 0xb50009a0 = some (.cbz .W64 true (.gpr 0) 308) := rfl

theorem decode_f100047f :
    Arm64.decode 0xf100047f = some (.addSubImm .W64 .SUBS .xzr (.gpr 3) 1 false) := rfl

theorem decode_54000281 :
    Arm64.decode 0x54000281 = some (.bCond .NE 80) := rfl

theorem decode_cb0400a9 :
    Arm64.decode 0xcb0400a9 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 5) (.gpr 4) .LSL 0) := rfl

theorem decode_f100053f :
    Arm64.decode 0xf100053f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) := rfl

theorem decode_54000881 :
    Arm64.decode 0x54000881 = some (.bCond .NE 272) := rfl

theorem decode_38646a69 :
    Arm64.decode 0x38646a69 = some (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 19) (.gpr 4) .UXTX 0)) := rfl

theorem decode_f103fd3f :
    Arm64.decode 0xf103fd3f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 255 false) := rfl

theorem decode_54000821 :
    Arm64.decode 0x54000821 = some (.bCond .NE 260) := rfl

theorem decode_d280003b :
    Arm64.decode 0xd280003b = some (.moveWide .W64 .MOVZ (.gpr 27) 1 0) := rfl

theorem decode_97fffc83 :
    Arm64.decode 0x97fffc83 = some (.bl (-3572)) := rfl

theorem decode_b5000700 :
    Arm64.decode 0xb5000700 = some (.cbz .W64 true (.gpr 0) 224) := rfl

theorem decode_f100107f :
    Arm64.decode 0xf100107f = some (.addSubImm .W64 .SUBS .xzr (.gpr 3) 4 false) := rfl

theorem decode_54000641 :
    Arm64.decode 0x54000641 = some (.bCond .NE 200) := rfl

theorem decode_eb1600bf :
    Arm64.decode 0xeb1600bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 22) .LSL 0) := rfl

theorem decode_54000601 :
    Arm64.decode 0x54000601 = some (.bCond .NE 192) := rfl

theorem decode_79000319 :
    Arm64.decode 0x79000319 = some (.str .H16 (.gpr 25) (.Offset (.gpr 24) 0)) := rfl

theorem decode_7900071a :
    Arm64.decode 0x7900071a = some (.str .H16 (.gpr 26) (.Offset (.gpr 24) 2)) := rfl

theorem decode_91001318 :
    Arm64.decode 0x91001318 = some (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 4 false) := rfl

theorem decode_f1002b5f :
    Arm64.decode 0xf1002b5f = some (.addSubImm .W64 .SUBS .xzr (.gpr 26) 10 false) := rfl

theorem decode_54000261 :
    Arm64.decode 0x54000261 = some (.bCond .NE 76) := rfl

theorem decode_d2802029 :
    Arm64.decode 0xd2802029 = some (.moveWide .W64 .MOVZ (.gpr 9) 257 0) := rfl

theorem decode_f2b44b49 :
    Arm64.decode 0xf2b44b49 = some (.moveWide .W64 .MOVK (.gpr 9) 41562 16) := rfl

theorem decode_f2c03069 :
    Arm64.decode 0xf2c03069 = some (.moveWide .W64 .MOVK (.gpr 9) 387 32) := rfl

theorem decode_f2e02089 :
    Arm64.decode 0xf2e02089 = some (.moveWide .W64 .MOVK (.gpr 9) 260 48) := rfl

theorem decode_eb09039f :
    Arm64.decode 0xeb09039f = some (.addSubShift .W64 .SUBS .xzr (.gpr 28) (.gpr 9) .LSL 0) := rfl

theorem decode_540001a1 :
    Arm64.decode 0x540001a1 = some (.bCond .NE 52) := rfl

theorem decode_8b190269 :
    Arm64.decode 0x8b190269 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 25) .LSL 0) := rfl

theorem decode_3940012a :
    Arm64.decode 0x3940012a = some (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 0)) := rfl

theorem decode_f100ad5f :
    Arm64.decode 0xf100ad5f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 43 false) := rfl

theorem decode_54000121 :
    Arm64.decode 0x54000121 = some (.bCond .NE 36) := rfl

theorem decode_3940052a :
    Arm64.decode 0x3940052a = some (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 1)) := rfl

theorem decode_f100195f :
    Arm64.decode 0xf100195f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 6 false) := rfl

theorem decode_540000c1 :
    Arm64.decode 0x540000c1 = some (.bCond .NE 24) := rfl

theorem decode_f94017e9 :
    Arm64.decode 0xf94017e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 40)) := rfl

theorem decode_cb090084 :
    Arm64.decode 0xcb090084 = some (.addSubShift .W64 .SUB (.gpr 4) (.gpr 4) (.gpr 9) .LSL 0) := rfl

theorem decode_cb0900a5 :
    Arm64.decode 0xcb0900a5 = some (.addSubShift .W64 .SUB (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0) := rfl

theorem decode_a90317e4 :
    Arm64.decode 0xa90317e4 = some (.stp .W64 (.gpr 4) (.gpr 5) (.Offset .sp 48)) := rfl

theorem decode_14000013 :
    Arm64.decode 0x14000013 = some (.b 76) := rfl

theorem decode_b400025b :
    Arm64.decode 0xb400025b = some (.cbz .W64 false (.gpr 27) 72) := rfl

theorem decode_f1000f5f :
    Arm64.decode 0xf1000f5f = some (.addSubImm .W64 .SUBS .xzr (.gpr 26) 3 false) := rfl

theorem decode_540002c1 :
    Arm64.decode 0x540002c1 = some (.bCond .NE 88) := rfl

theorem decode_3940052b :
    Arm64.decode 0x3940052b = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 1)) := rfl

theorem decode_3940092c :
    Arm64.decode 0x3940092c = some (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 9) 2)) := rfl

theorem decode_390103ea :
    Arm64.decode 0x390103ea = some (.str .B8 (.gpr 10) (.Offset .sp 64)) := rfl

theorem decode_390107eb :
    Arm64.decode 0x390107eb = some (.str .B8 (.gpr 11) (.Offset .sp 65)) := rfl

theorem decode_39010bec :
    Arm64.decode 0x39010bec = some (.str .B8 (.gpr 12) (.Offset .sp 66)) := rfl

theorem decode_f90027fa :
    Arm64.decode 0xf90027fa = some (.str .X64 (.gpr 26) (.Offset .sp 72)) := rfl

theorem decode_910103e0 :
    Arm64.decode 0x910103e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 64 false) := rfl

theorem decode_910123e1 :
    Arm64.decode 0x910123e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 72 false) := rfl

theorem decode_910143e2 :
    Arm64.decode 0x910143e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 80 false) := rfl

theorem decode_94000020 :
    Arm64.decode 0x94000020 = some (.bl 128) := rfl

theorem decode_b5000120 :
    Arm64.decode 0xb5000120 = some (.cbz .W64 true (.gpr 0) 36) := rfl

theorem decode_f9402be9 :
    Arm64.decode 0xf9402be9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80)) := rfl

theorem decode_b40000e9 :
    Arm64.decode 0xb40000e9 = some (.cbz .W64 false (.gpr 9) 28) := rfl

theorem decode_aa1603f4 :
    Arm64.decode 0xaa1603f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_17ffff6e :
    Arm64.decode 0x17ffff6e = some (.b (-584)) := rfl

theorem decode_a94317e4 :
    Arm64.decode 0xa94317e4 = some (.ldp .W64 false (.gpr 4) (.gpr 5) (.Offset .sp 48)) := rfl

theorem decode_b4000064 :
    Arm64.decode 0xb4000064 = some (.cbz .W64 false (.gpr 4) 12) := rfl

theorem decode_d2800023 :
    Arm64.decode 0xd2800023 = some (.moveWide .W64 .MOVZ (.gpr 3) 1 0) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_d2800003 :
    Arm64.decode 0xd2800003 = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := rfl

theorem decode_d2800004 :
    Arm64.decode 0xd2800004 = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := rfl

theorem decode_d2800005 :
    Arm64.decode 0xd2800005 = some (.moveWide .W64 .MOVZ (.gpr 5) 0 0) := rfl

theorem decode_a90012e3 :
    Arm64.decode 0xa90012e3 = some (.stp .W64 (.gpr 3) (.gpr 4) (.Offset (.gpr 23) 0)) := rfl

theorem decode_f9000ae5 :
    Arm64.decode 0xf9000ae5 = some (.str .X64 (.gpr 5) (.Offset (.gpr 23) 16)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_9113c3ff :
    Arm64.decode 0x9113c3ff = some (.addSubImm .W64 .ADD .sp .sp 1264 false) := rfl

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

theorem decode_a8c67bfd :
    Arm64.decode 0xa8c67bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.CertExts.ARM64
