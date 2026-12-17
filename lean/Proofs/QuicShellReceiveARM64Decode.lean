import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellUDP.Receive.ARM64
open Arm64

theorem linuxService (s : State) (svc : State → State) :
    execInstWithSvc svc (.system false 0) s = svc s := rfl

theorem decode_a9b77bfd :
    Arm64.decode 0xa9b77bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) := rfl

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

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0103f4 :
    Arm64.decode 0xaa0103f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_d2800015 :
    Arm64.decode 0xd2800015 = some (.moveWide .W64 .MOVZ (.gpr 21) 0 0) := rfl

theorem decode_f9400669 :
    Arm64.decode 0xf9400669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) := rfl

theorem decode_eb0902bf :
    Arm64.decode 0xeb0902bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) := rfl

theorem decode_54000522 :
    Arm64.decode 0x54000522 = some (.bCond .CS 164) := rfl

theorem decode_d280050a :
    Arm64.decode 0xd280050a = some (.moveWide .W64 .MOVZ (.gpr 10) 40 0) := rfl

theorem decode_9b0a4ea9 :
    Arm64.decode 0x9b0a4ea9 = some (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) := rfl

theorem decode_f9400936 :
    Arm64.decode 0xf9400936 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) := rfl

theorem decode_f9400289 :
    Arm64.decode 0xf9400289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := rfl

theorem decode_f9400a8a :
    Arm64.decode 0xf9400a8a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) := rfl

theorem decode_f940068b :
    Arm64.decode 0xf940068b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) := rfl

theorem decode_cb0b0129 :
    Arm64.decode 0xcb0b0129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) := rfl

theorem decode_cb0a0129 :
    Arm64.decode 0xcb0a0129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_f121013f :
    Arm64.decode 0xf121013f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) := rfl

theorem decode_540003e3 :
    Arm64.decode 0x540003e3 = some (.bCond .CC 124) := rfl

theorem decode_8b0b0297 :
    Arm64.decode 0x8b0b0297 = some (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) := rfl

theorem decode_8b0a02f7 :
    Arm64.decode 0x8b0a02f7 = some (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) := rfl

theorem decode_d2800409 :
    Arm64.decode 0xd2800409 = some (.moveWide .W64 .MOVZ (.gpr 9) 32 0) := rfl

theorem decode_b90083e9 :
    Arm64.decode 0xb90083e9 = some (.str .W32 (.gpr 9) (.Offset .sp 128)) := rfl

theorem decode_aa1603e0 :
    Arm64.decode 0xaa1603e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_910102e1 :
    Arm64.decode 0x910102e1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) := rfl

theorem decode_d2810002 :
    Arm64.decode 0xd2810002 = some (.moveWide .W64 .MOVZ (.gpr 2) 2048 0) := rfl

theorem decode_d2800803 :
    Arm64.decode 0xd2800803 = some (.moveWide .W64 .MOVZ (.gpr 3) 64 0) := rfl

theorem decode_910183e4 :
    Arm64.decode 0x910183e4 = some (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) := rfl

theorem decode_910203e5 :
    Arm64.decode 0x910203e5 = some (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) := rfl

theorem decode_d28019e8 :
    Arm64.decode 0xd28019e8 = some (.moveWide .W64 .MOVZ (.gpr 8) 207 0) := rfl

theorem decode_d4000001 :
    Arm64.decode 0xd4000001 = some (.system false 0) := rfl

theorem decode_b13ffc1f :
    Arm64.decode 0xb13ffc1f = some (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) := rfl

theorem decode_540001e2 :
    Arm64.decode 0x540001e2 = some (.bCond .CS 60) := rfl

theorem decode_f9001ee0 :
    Arm64.decode 0xf9001ee0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) := rfl

theorem decode_91011c09 :
    Arm64.decode 0x91011c09 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) := rfl

theorem decode_927df129 :
    Arm64.decode 0x927df129 = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) := rfl

theorem decode_f90002e9 :
    Arm64.decode 0xf90002e9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) := rfl

theorem decode_d280002a :
    Arm64.decode 0xd280002a = some (.moveWide .W64 .MOVZ (.gpr 10) 1 0) := rfl

theorem decode_f90006ea :
    Arm64.decode 0xf90006ea = some (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) := rfl

theorem decode_f9000af5 :
    Arm64.decode 0xf9000af5 = some (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) := rfl

theorem decode_8b09014a :
    Arm64.decode 0x8b09014a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_f9000a8a :
    Arm64.decode 0xf9000a8a = some (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) := rfl

theorem decode_910062e1 :
    Arm64.decode 0x910062e1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) := rfl

theorem decode_910183e0 :
    Arm64.decode 0x910183e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) := rfl

theorem decode_97ffff03 :
    Arm64.decode 0x97ffff03 = some (.bl (-1012)) := rfl

theorem decode_17ffffde :
    Arm64.decode 0x17ffffde = some (.b (-136)) := rfl

theorem decode_910006b5 :
    Arm64.decode 0x910006b5 = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) := rfl

theorem decode_17ffffd6 :
    Arm64.decode 0x17ffffd6 = some (.b (-168)) := rfl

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

theorem decode_a8c97bfd :
    Arm64.decode 0xa8c97bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

theorem decode_540004e2 :
    Arm64.decode 0x540004e2 = some (.bCond .CS 156) := rfl

theorem decode_540003a3 :
    Arm64.decode 0x540003a3 = some (.bCond .CC 116) := rfl

theorem decode_52800409 :
    Arm64.decode 0x52800409 = some (.moveWide .W32 .MOVZ (.gpr 9) 32 0) := rfl

theorem decode_52801003 :
    Arm64.decode 0x52801003 = some (.moveWide .W32 .MOVZ (.gpr 3) 128 0) := rfl

theorem decode_94002060 :
    Arm64.decode 0x94002060 = some (.bl 33152) := rfl

theorem decode_b7f801e0 :
    Arm64.decode 0xb7f801e0 = some (.tbz .W64 true (.gpr 0) 63 60) := rfl

theorem decode_97fffef9 :
    Arm64.decode 0x97fffef9 = some (.bl (-1052)) := rfl

theorem decode_17ffffe0 :
    Arm64.decode 0x17ffffe0 = some (.b (-128)) := rfl

theorem decode_17ffffd8 :
    Arm64.decode 0x17ffffd8 = some (.b (-160)) := rfl

theorem decode_90000070 :
    Arm64.decode 0x90000070 = some (.adr true (.gpr 16) 49152) := rfl

theorem decode_f9403e10 :
    Arm64.decode 0xf9403e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 120)) := rfl

theorem decode_d61f0200 :
    Arm64.decode 0xd61f0200 = some (.br (.gpr 16)) := rfl

theorem decode_52810002 :
    Arm64.decode 0x52810002 = some (.moveWide .W32 .MOVZ (.gpr 2) 2048 0) := rfl

theorem decode_52800003 :
    Arm64.decode 0x52800003 = some (.moveWide .W32 .MOVZ (.gpr 3) 0 0) := rfl

theorem decode_9400030f :
    Arm64.decode 0x9400030f = some (.bl 3132) := rfl

theorem decode_3100041f :
    Arm64.decode 0x3100041f = some (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) := rfl

theorem decode_54000200 :
    Arm64.decode 0x54000200 = some (.bCond .EQ 64) := rfl

theorem decode_2a0003e0 :
    Arm64.decode 0x2a0003e0 = some (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_97fffedf :
    Arm64.decode 0x97fffedf = some (.bl (-1156)) := rfl

theorem decode_b0000010 :
    Arm64.decode 0xb0000010 = some (.adr true (.gpr 16) 4096) := rfl

theorem decode_f9461a10 :
    Arm64.decode 0xf9461a10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3120)) := rfl

end Quic.ShellUDP.Receive.ARM64
