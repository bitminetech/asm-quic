import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellUDP.ARM64
open Arm64

theorem linuxService (s : State) (svc : State → State) :
    execInstWithSvc svc (.system false 0) s = svc s := rfl

theorem decode_52800003 :
    Arm64.decode 0x52800003 = some (.moveWide .W32 .MOVZ (.gpr 3) 0 0) := rfl

theorem decode_52801003 :
    Arm64.decode 0x52801003 = some (.moveWide .W32 .MOVZ (.gpr 3) 128 0) := rfl

theorem decode_54000342 :
    Arm64.decode 0x54000342 = some (.bCond .CS 104) := rfl

theorem decode_54000362 :
    Arm64.decode 0x54000362 = some (.bCond .CS 108) := rfl

theorem decode_90000070 :
    Arm64.decode 0x90000070 = some (.adr true (.gpr 16) 49152) := rfl

theorem decode_94000338 :
    Arm64.decode 0x94000338 = some (.bl 3296) := rfl

theorem decode_9400208f :
    Arm64.decode 0x9400208f = some (.bl 33340) := rfl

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

theorem decode_f9400429 :
    Arm64.decode 0xf9400429 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) := rfl

theorem decode_8b090034 :
    Arm64.decode 0x8b090034 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_f940082a :
    Arm64.decode 0xf940082a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) := rfl

theorem decode_8b0a0295 :
    Arm64.decode 0x8b0a0295 = some (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) := rfl

theorem decode_eb15029f :
    Arm64.decode 0xeb15029f = some (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) := rfl

theorem decode_aa1403f6 :
    Arm64.decode 0xaa1403f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_f94002c9 :
    Arm64.decode 0xf94002c9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) := rfl

theorem decode_8b090294 :
    Arm64.decode 0x8b090294 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) := rfl

theorem decode_f94006c9 :
    Arm64.decode 0xf94006c9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) := rfl

theorem decode_f100053f :
    Arm64.decode 0xf100053f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) := rfl

theorem decode_54ffff21 :
    Arm64.decode 0x54ffff21 = some (.bCond .NE (-28)) := rfl

theorem decode_f9400ac9 :
    Arm64.decode 0xf9400ac9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) := rfl

theorem decode_f940066a :
    Arm64.decode 0xf940066a = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) := rfl

theorem decode_eb0a013f :
    Arm64.decode 0xeb0a013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_54fffea2 :
    Arm64.decode 0x54fffea2 = some (.bCond .CS (-44)) := rfl

theorem decode_d280050a :
    Arm64.decode 0xd280050a = some (.moveWide .W64 .MOVZ (.gpr 10) 40 0) := rfl

theorem decode_9b0a4d37 :
    Arm64.decode 0x9b0a4d37 = some (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) := rfl

theorem decode_f9400af8 :
    Arm64.decode 0xf9400af8 = some (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) := rfl

theorem decode_910062c0 :
    Arm64.decode 0x910062c0 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_910203e2 :
    Arm64.decode 0x910203e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := rfl

theorem decode_97ffff2a :
    Arm64.decode 0x97ffff2a = some (.bl (-856)) := rfl

theorem decode_f94043e5 :
    Arm64.decode 0xf94043e5 = some (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) := rfl

theorem decode_aa1803e0 :
    Arm64.decode 0xaa1803e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) := rfl

theorem decode_910102c1 :
    Arm64.decode 0x910102c1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) := rfl

theorem decode_f9401ec2 :
    Arm64.decode 0xf9401ec2 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) := rfl

theorem decode_d2800803 :
    Arm64.decode 0xd2800803 = some (.moveWide .W64 .MOVZ (.gpr 3) 64 0) := rfl

theorem decode_910183e4 :
    Arm64.decode 0x910183e4 = some (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) := rfl

theorem decode_d28019c8 :
    Arm64.decode 0xd28019c8 = some (.moveWide .W64 .MOVZ (.gpr 8) 206 0) := rfl

theorem decode_d4000001 :
    Arm64.decode 0xd4000001 = some (.system false 0) := rfl

theorem decode_17ffffe5 :
    Arm64.decode 0x17ffffe5 = some (.b (-108)) := rfl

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

theorem decode_97ffff1a :
    Arm64.decode 0x97ffff1a = some (.bl (-920)) := rfl

theorem decode_17ffffe6 :
    Arm64.decode 0x17ffffe6 = some (.b (-104)) := rfl

theorem decode_f9404210 :
    Arm64.decode 0xf9404210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 128)) := rfl

theorem decode_d61f0200 :
    Arm64.decode 0xd61f0200 = some (.br (.gpr 16)) := rfl

theorem decode_97ffff06 :
    Arm64.decode 0x97ffff06 = some (.bl (-1000)) := rfl

theorem decode_b0000010 :
    Arm64.decode 0xb0000010 = some (.adr true (.gpr 16) 4096) := rfl

theorem decode_f9461e10 :
    Arm64.decode 0xf9461e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3128)) := rfl

end Quic.ShellUDP.ARM64
