import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellTime.ARM64
open Arm64

theorem linuxService (s : State) (svc : State → State) :
    execInstWithSvc svc (.system false 0) s = svc s := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_35000040 :
    Arm64.decode 0x35000040 = some (.cbz .W32 true (.gpr 0) 8) := rfl

theorem decode_52800000 :
    Arm64.decode 0x52800000 = some (.moveWide .W32 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_52800043 :
    Arm64.decode 0x52800043 = some (.moveWide .W32 .MOVZ (.gpr 3) 2 0) := rfl

theorem decode_52800402 :
    Arm64.decode 0x52800402 = some (.moveWide .W32 .MOVZ (.gpr 2) 32 0) := rfl

theorem decode_54000061 :
    Arm64.decode 0x54000061 = some (.bCond .NE 12) := rfl

theorem decode_54000162 :
    Arm64.decode 0x54000162 = some (.bCond .CS 44) := rfl

theorem decode_54000182 :
    Arm64.decode 0x54000182 = some (.bCond .CS 48) := rfl

theorem decode_54000261 :
    Arm64.decode 0x54000261 = some (.bCond .NE 76) := rfl

theorem decode_54000421 :
    Arm64.decode 0x54000421 = some (.bCond .NE 132) := rfl

theorem decode_90000070 :
    Arm64.decode 0x90000070 = some (.adr true (.gpr 16) 49152) := rfl

theorem decode_91000260 :
    Arm64.decode 0x91000260 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 0 false) := rfl

theorem decode_91004260 :
    Arm64.decode 0x91004260 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) := rfl

theorem decode_91004261 :
    Arm64.decode 0x91004261 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 16 false) := rfl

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

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_d2800020 :
    Arm64.decode 0xd2800020 = some (.moveWide .W64 .MOVZ (.gpr 0) 1 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_d2800e28 :
    Arm64.decode 0xd2800e28 = some (.moveWide .W64 .MOVZ (.gpr 8) 113 0) := rfl

theorem decode_d4000001 :
    Arm64.decode 0xd4000001 = some (.system false 0) := rfl

theorem decode_f100001f :
    Arm64.decode 0xf100001f = some (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) := rfl

theorem decode_a9462be9 :
    Arm64.decode 0xa9462be9 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 96)) := rfl

theorem decode_d288480b :
    Arm64.decode 0xd288480b = some (.moveWide .W64 .MOVZ (.gpr 11) 16960 0) := rfl

theorem decode_f2a001eb :
    Arm64.decode 0xf2a001eb = some (.moveWide .W64 .MOVK (.gpr 11) 15 16) := rfl

theorem decode_9b0b7d29 :
    Arm64.decode 0x9b0b7d29 = some (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr) := rfl

theorem decode_d2807d0c :
    Arm64.decode 0xd2807d0c = some (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) := rfl

theorem decode_9acc094a :
    Arm64.decode 0x9acc094a = some (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 12)) := rfl

theorem decode_8b0a0129 :
    Arm64.decode 0x8b0a0129 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_f9000269 :
    Arm64.decode 0xf9000269 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_f94033e9 :
    Arm64.decode 0xf94033e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_f9000669 :
    Arm64.decode 0xf9000669 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) := rfl

theorem decode_d2800014 :
    Arm64.decode 0xd2800014 = some (.moveWide .W64 .MOVZ (.gpr 20) 0 0) := rfl

theorem decode_f100829f :
    Arm64.decode 0xf100829f = some (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) := rfl

theorem decode_8b140000 :
    Arm64.decode 0x8b140000 = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 20) .LSL 0) := rfl

theorem decode_d2800401 :
    Arm64.decode 0xd2800401 = some (.moveWide .W64 .MOVZ (.gpr 1) 32 0) := rfl

theorem decode_cb140021 :
    Arm64.decode 0xcb140021 = some (.addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 20) .LSL 0) := rfl

theorem decode_d2800002 :
    Arm64.decode 0xd2800002 = some (.moveWide .W64 .MOVZ (.gpr 2) 0 0) := rfl

theorem decode_d28022c8 :
    Arm64.decode 0xd28022c8 = some (.moveWide .W64 .MOVZ (.gpr 8) 278 0) := rfl

theorem decode_540000ad :
    Arm64.decode 0x540000ad = some (.bCond .LE 20) := rfl

theorem decode_8b000294 :
    Arm64.decode 0x8b000294 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 0) .LSL 0) := rfl

theorem decode_17fffff4 :
    Arm64.decode 0x17fffff4 = some (.b (-48)) := rfl

theorem decode_d2800120 :
    Arm64.decode 0xd2800120 = some (.moveWide .W64 .MOVZ (.gpr 0) 9 0) := rfl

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

theorem decode_a9b67bfd :
    Arm64.decode 0xa9b67bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-160))) := rfl

theorem decode_f9400034 :
    Arm64.decode 0xf9400034 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) := rfl

theorem decode_910243e1 :
    Arm64.decode 0x910243e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 144 false) := rfl

theorem decode_b50004e0 :
    Arm64.decode 0xb50004e0 = some (.cbz .W64 true (.gpr 0) 156) := rfl

theorem decode_a9492be9 :
    Arm64.decode 0xa9492be9 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 144)) := rfl

theorem decode_eb09028d :
    Arm64.decode 0xeb09028d = some (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 9) .LSL 0) := rfl

theorem decode_9a8d33ed :
    Arm64.decode 0x9a8d33ed = some (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) := rfl

theorem decode_d290e00e :
    Arm64.decode 0xd290e00e = some (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) := rfl

theorem decode_f2a0726e :
    Arm64.decode 0xf2a0726e = some (.moveWide .W64 .MOVK (.gpr 14) 915 16) := rfl

theorem decode_eb0e01bf :
    Arm64.decode 0xeb0e01bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) := rfl

theorem decode_9a8e31ad :
    Arm64.decode 0x9a8e31ad = some (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) := rfl

theorem decode_9acb09af :
    Arm64.decode 0x9acb09af = some (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 13) (.gpr 11)) := rfl

theorem decode_9b0bb5f0 :
    Arm64.decode 0x9b0bb5f0 = some (.dataProc3 .W64 .MSUB (.gpr 16) (.gpr 15) (.gpr 11) (.gpr 13)) := rfl

theorem decode_9b0c7e10 :
    Arm64.decode 0x9b0c7e10 = some (.dataProc3 .W64 .MADD (.gpr 16) (.gpr 16) (.gpr 12) .xzr) := rfl

theorem decode_a90843ef :
    Arm64.decode 0xa90843ef = some (.stp .W64 (.gpr 15) (.gpr 16) (.Offset .sp 128)) := rfl

theorem decode_f9400675 :
    Arm64.decode 0xf9400675 = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) := rfl

theorem decode_d2800016 :
    Arm64.decode 0xd2800016 = some (.moveWide .W64 .MOVZ (.gpr 22) 0 0) := rfl

theorem decode_eb1502df :
    Arm64.decode 0xeb1502df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) := rfl

theorem decode_d280050a :
    Arm64.decode 0xd280050a = some (.moveWide .W64 .MOVZ (.gpr 10) 40 0) := rfl

theorem decode_9b0a4ec9 :
    Arm64.decode 0x9b0a4ec9 = some (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) := rfl

theorem decode_f9400929 :
    Arm64.decode 0xf9400929 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) := rfl

theorem decode_910183ea :
    Arm64.decode 0x910183ea = some (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) := rfl

theorem decode_8b160d4a :
    Arm64.decode 0x8b160d4a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 3) := rfl

theorem decode_b9000149 :
    Arm64.decode 0xb9000149 = some (.str .W32 (.gpr 9) (.Offset (.gpr 10) 0)) := rfl

theorem decode_5280002b :
    Arm64.decode 0x5280002b = some (.moveWide .W32 .MOVZ (.gpr 11) 1 0) := rfl

theorem decode_b900054b :
    Arm64.decode 0xb900054b = some (.str .W32 (.gpr 11) (.Offset (.gpr 10) 4)) := rfl

theorem decode_910006d6 :
    Arm64.decode 0x910006d6 = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) := rfl

theorem decode_17fffff5 :
    Arm64.decode 0x17fffff5 = some (.b (-44)) := rfl

theorem decode_910183e0 :
    Arm64.decode 0x910183e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) := rfl

theorem decode_aa1503e1 :
    Arm64.decode 0xaa1503e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_910203e2 :
    Arm64.decode 0x910203e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := rfl

theorem decode_d2800003 :
    Arm64.decode 0xd2800003 = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := rfl

theorem decode_d2800104 :
    Arm64.decode 0xd2800104 = some (.moveWide .W64 .MOVZ (.gpr 4) 8 0) := rfl

theorem decode_d2800928 :
    Arm64.decode 0xd2800928 = some (.moveWide .W64 .MOVZ (.gpr 8) 73 0) := rfl

theorem decode_a8ca7bfd :
    Arm64.decode 0xa8ca7bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 160)) := rfl

theorem decode_a9ba7bfd :
    Arm64.decode 0xa9ba7bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := rfl

theorem decode_d2800134 :
    Arm64.decode 0xd2800134 = some (.moveWide .W64 .MOVZ (.gpr 20) 9 0) := rfl

theorem decode_528000c0 :
    Arm64.decode 0x528000c0 = some (.moveWide .W32 .MOVZ (.gpr 0) 6 0) := rfl

theorem decode_94002005 :
    Arm64.decode 0x94002005 = some (.bl 32788) := rfl

theorem decode_b4000200 :
    Arm64.decode 0xb4000200 = some (.cbz .W64 false (.gpr 0) 64) := rfl

theorem decode_d2807d09 :
    Arm64.decode 0xd2807d09 = some (.moveWide .W64 .MOVZ (.gpr 9) 1000 0) := rfl

theorem decode_9ac90800 :
    Arm64.decode 0x9ac90800 = some (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) := rfl

theorem decode_f9000260 :
    Arm64.decode 0xf9000260 = some (.str .X64 (.gpr 0) (.Offset (.gpr 19) 0)) := rfl

theorem decode_94001fff :
    Arm64.decode 0x94001fff = some (.bl 32764) := rfl

theorem decode_b4000140 :
    Arm64.decode 0xb4000140 = some (.cbz .W64 false (.gpr 0) 40) := rfl

theorem decode_d2994009 :
    Arm64.decode 0xd2994009 = some (.moveWide .W64 .MOVZ (.gpr 9) 51712 0) := rfl

theorem decode_f2a77349 :
    Arm64.decode 0xf2a77349 = some (.moveWide .W64 .MOVK (.gpr 9) 15258 16) := rfl

theorem decode_f9000660 :
    Arm64.decode 0xf9000660 = some (.str .X64 (.gpr 0) (.Offset (.gpr 19) 8)) := rfl

theorem decode_94001ff4 :
    Arm64.decode 0x94001ff4 = some (.bl 32720) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_a8c67bfd :
    Arm64.decode 0xa8c67bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := rfl

theorem decode_f9403610 :
    Arm64.decode 0xf9403610 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 104)) := rfl

theorem decode_d61f0200 :
    Arm64.decode 0xd61f0200 = some (.br (.gpr 16)) := rfl

theorem decode_f9403210 :
    Arm64.decode 0xf9403210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 96)) := rfl

theorem decode_a9b87bfd :
    Arm64.decode 0xa9b87bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))) := rfl

theorem decode_94002035 :
    Arm64.decode 0x94002035 = some (.bl 32980) := rfl

theorem decode_b40003a0 :
    Arm64.decode 0xb40003a0 = some (.cbz .W64 false (.gpr 0) 116) := rfl

theorem decode_9acc0809 :
    Arm64.decode 0x9acc0809 = some (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 0) (.gpr 12)) := rfl

theorem decode_910f9dad :
    Arm64.decode 0x910f9dad = some (.addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 999 false) := rfl

theorem decode_9acc09b7 :
    Arm64.decode 0x9acc09b7 = some (.dataProc2 .W64 .UDIV (.gpr 23) (.gpr 13) (.gpr 12)) := rfl

theorem decode_2a1503e1 :
    Arm64.decode 0x2a1503e1 = some (.logicalShift .W32 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_2a1703e2 :
    Arm64.decode 0x2a1703e2 = some (.logicalShift .W32 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) := rfl

theorem decode_9400201b :
    Arm64.decode 0x9400201b = some (.bl 32876) := rfl

theorem decode_a8c87bfd :
    Arm64.decode 0xa8c87bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)) := rfl

theorem decode_f9403a10 :
    Arm64.decode 0xf9403a10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 112)) := rfl

theorem decode_97fffeb2 :
    Arm64.decode 0x97fffeb2 = some (.bl (-1336)) := rfl

theorem decode_940002b6 :
    Arm64.decode 0x940002b6 = some (.bl 2776) := rfl

theorem decode_d290000a :
    Arm64.decode 0xd290000a = some (.moveWide .W64 .MOVZ (.gpr 10) 32768 0) := rfl

theorem decode_f2baa7ca :
    Arm64.decode 0xf2baa7ca = some (.moveWide .W64 .MOVK (.gpr 10) 54590 16) := rfl

theorem decode_f2d63bca :
    Arm64.decode 0xf2d63bca = some (.moveWide .W64 .MOVK (.gpr 10) 45534 32) := rfl

theorem decode_f2e033aa :
    Arm64.decode 0xf2e033aa = some (.moveWide .W64 .MOVK (.gpr 10) 413 48) := rfl

theorem decode_cb0a0129 :
    Arm64.decode 0xcb0a0129 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_d292d00a :
    Arm64.decode 0xd292d00a = some (.moveWide .W64 .MOVZ (.gpr 10) 38528 0) := rfl

theorem decode_f2a0130a :
    Arm64.decode 0xf2a0130a = some (.moveWide .W64 .MOVK (.gpr 10) 152 16) := rfl

theorem decode_9aca0929 :
    Arm64.decode 0x9aca0929 = some (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10)) := rfl

theorem decode_940002aa :
    Arm64.decode 0x940002aa = some (.bl 2728) := rfl

theorem decode_b0000010 :
    Arm64.decode 0xb0000010 = some (.adr true (.gpr 16) 4096) := rfl

theorem decode_f945da10 :
    Arm64.decode 0xf945da10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 2992)) := rfl

theorem decode_f9462e10 :
    Arm64.decode 0xf9462e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3160)) := rfl

theorem decode_97fffee6 :
    Arm64.decode 0x97fffee6 = some (.bl (-1128)) := rfl

theorem decode_f94033ed :
    Arm64.decode 0xf94033ed = some (.ldr .W64 .X64 false (.gpr 13) (.Offset .sp 96)) := rfl

theorem decode_eb0d028d :
    Arm64.decode 0xeb0d028d = some (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 13) .LSL 0) := rfl

theorem decode_8b16114a :
    Arm64.decode 0x8b16114a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 4) := rfl

theorem decode_f9000149 :
    Arm64.decode 0xf9000149 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 0)) := rfl

theorem decode_5280200b :
    Arm64.decode 0x5280200b = some (.moveWide .W32 .MOVZ (.gpr 11) 256 0) := rfl

theorem decode_b900094b :
    Arm64.decode 0xb900094b = some (.str .W32 (.gpr 11) (.Offset (.gpr 10) 8)) := rfl

theorem decode_b40000f5 :
    Arm64.decode 0xb40000f5 = some (.cbz .W64 false (.gpr 21) 28) := rfl

theorem decode_940002cc :
    Arm64.decode 0x940002cc = some (.bl 2864) := rfl

theorem decode_3100041f :
    Arm64.decode 0x3100041f = some (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) := rfl

theorem decode_2a1703e0 :
    Arm64.decode 0x2a1703e0 = some (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) := rfl

theorem decode_9400029e :
    Arm64.decode 0x9400029e = some (.bl 2680) := rfl

theorem decode_f9460210 :
    Arm64.decode 0xf9460210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3072)) := rfl

theorem decode_f945ea10 :
    Arm64.decode 0xf945ea10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3024)) := rfl

end Quic.ShellTime.ARM64
