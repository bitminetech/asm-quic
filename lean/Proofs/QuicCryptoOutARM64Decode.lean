import Expected.QuicCryptoOutARM64Program
namespace Quic.CryptoOut.ARM64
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

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0103f6 :
    Arm64.decode 0xaa0103f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_f9400055 :
    Arm64.decode 0xf9400055 = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 2) 0)) := rfl

theorem decode_8b150275 :
    Arm64.decode 0x8b150275 = some (.addSubShift .W64 .ADD (.gpr 21) (.gpr 19) (.gpr 21) .LSL 0) := rfl

theorem decode_f9400454 :
    Arm64.decode 0xf9400454 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 2) 8)) := rfl

theorem decode_8b140274 :
    Arm64.decode 0x8b140274 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 20) .LSL 0) := rfl

theorem decode_f9400857 :
    Arm64.decode 0xf9400857 = some (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 2) 16)) := rfl

theorem decode_f13fc2ff :
    Arm64.decode 0xf13fc2ff = some (.addSubImm .W64 .SUBS .xzr (.gpr 23) 4080 false) := rfl

theorem decode_54000608 :
    Arm64.decode 0x54000608 = some (.bCond .HI 192) := rfl

theorem decode_d283a209 :
    Arm64.decode 0xd283a209 = some (.moveWide .W64 .MOVZ (.gpr 9) 7440 0) := rfl

theorem decode_cb170129 :
    Arm64.decode 0xcb170129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 23) .LSL 0) := rfl

theorem decode_f940028a :
    Arm64.decode 0xf940028a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 0)) := rfl

theorem decode_eb09015f :
    Arm64.decode 0xeb09015f = some (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_54000568 :
    Arm64.decode 0x54000568 = some (.bCond .HI 172) := rfl

theorem decode_f94002a9 :
    Arm64.decode 0xf94002a9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0)) := rfl

theorem decode_b50001a9 :
    Arm64.decode 0xb50001a9 = some (.cbz .W64 true (.gpr 9) 52) := rfl

theorem decode_d281fe09 :
    Arm64.decode 0xd281fe09 = some (.moveWide .W64 .MOVZ (.gpr 9) 4080 0) := rfl

theorem decode_f90033e9 :
    Arm64.decode 0xf90033e9 = some (.str .X64 (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97ffeae6 :
    Arm64.decode 0x97ffeae6 = some (.bl (-21608)) := rfl

theorem decode_f94037e9 :
    Arm64.decode 0xf94037e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 104)) := rfl

theorem decode_b40003e9 :
    Arm64.decode 0xb40003e9 = some (.cbz .W64 false (.gpr 9) 124) := rfl

theorem decode_f90002a9 :
    Arm64.decode 0xf90002a9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) := rfl

theorem decode_f90006bf :
    Arm64.decode 0xf90006bf = some (.str .X64 .xzr (.Offset (.gpr 21) 8)) := rfl

theorem decode_f9000abf :
    Arm64.decode 0xf9000abf = some (.str .X64 .xzr (.Offset (.gpr 21) 16)) := rfl

theorem decode_14000006 :
    Arm64.decode 0x14000006 = some (.b 24) := rfl

theorem decode_f94006aa :
    Arm64.decode 0xf94006aa = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 8)) := rfl

theorem decode_54000308 :
    Arm64.decode 0x54000308 = some (.bCond .HI 96) := rfl

theorem decode_f90033f7 :
    Arm64.decode 0xf90033f7 = some (.str .X64 (.gpr 23) (.Offset .sp 96)) := rfl

theorem decode_f90037ff :
    Arm64.decode 0xf90037ff = some (.str .X64 .xzr (.Offset .sp 104)) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_aa1603e1 :
    Arm64.decode 0xaa1603e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_910183e2 :
    Arm64.decode 0x910183e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := rfl

theorem decode_97fffdc1 :
    Arm64.decode 0x97fffdc1 = some (.bl (-2300)) := rfl

theorem decode_8b090269 :
    Arm64.decode 0x8b090269 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_8b0a0129 :
    Arm64.decode 0x8b0a0129 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_8b17014a :
    Arm64.decode 0x8b17014a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 23) .LSL 0) := rfl

theorem decode_d280000b :
    Arm64.decode 0xd280000b = some (.moveWide .W64 .MOVZ (.gpr 11) 0 0) := rfl

theorem decode_eb17017f :
    Arm64.decode 0xeb17017f = some (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) := rfl

theorem decode_540000a0 :
    Arm64.decode 0x540000a0 = some (.bCond .EQ 20) := rfl

theorem decode_386b6acc :
    Arm64.decode 0x386b6acc = some (.ldr .W32 .B8 false (.gpr 12) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 0)) := rfl

theorem decode_382b692c :
    Arm64.decode 0x382b692c = some (.str .B8 (.gpr 12) (.RegOffset (.gpr 9) (.gpr 11) .UXTX 0)) := rfl

theorem decode_9100056b :
    Arm64.decode 0x9100056b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 1 false) := rfl

theorem decode_17fffffb :
    Arm64.decode 0x17fffffb = some (.b (-20)) := rfl

theorem decode_f90006aa :
    Arm64.decode 0xf90006aa = some (.str .X64 (.gpr 10) (.Offset (.gpr 21) 8)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_d2800040 :
    Arm64.decode 0xd2800040 = some (.moveWide .W64 .MOVZ (.gpr 0) 2 0) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_d2800020 :
    Arm64.decode 0xd2800020 = some (.moveWide .W64 .MOVZ (.gpr 0) 1 0) := rfl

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

end Quic.CryptoOut.ARM64
