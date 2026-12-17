import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellUDP.Bind.ARM64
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

theorem decode_aa0203f5 :
    Arm64.decode 0xaa0203f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_f9400669 :
    Arm64.decode 0xf9400669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) := rfl

theorem decode_d2800020 :
    Arm64.decode 0xd2800020 = some (.moveWide .W64 .MOVZ (.gpr 0) 1 0) := rfl

theorem decode_f100113f :
    Arm64.decode 0xf100113f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) := rfl

theorem decode_54000b82 :
    Arm64.decode 0x54000b82 = some (.bCond .CS 368) := rfl

theorem decode_92800009 :
    Arm64.decode 0x92800009 = some (.moveWide .W64 .MOVN (.gpr 9) 0 0) := rfl

theorem decode_f90002a9 :
    Arm64.decode 0xf90002a9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) := rfl

theorem decode_f90006a9 :
    Arm64.decode 0xf90006a9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) := rfl

theorem decode_f9000abf :
    Arm64.decode 0xf9000abf = some (.str .X64 .xzr (.Offset (.gpr 21) 16)) := rfl

theorem decode_f9000ebf :
    Arm64.decode 0xf9000ebf = some (.str .X64 .xzr (.Offset (.gpr 21) 24)) := rfl

theorem decode_f90012bf :
    Arm64.decode 0xf90012bf = some (.str .X64 .xzr (.Offset (.gpr 21) 32)) := rfl

theorem decode_f9400289 :
    Arm64.decode 0xf9400289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := rfl

theorem decode_d2800040 :
    Arm64.decode 0xd2800040 = some (.moveWide .W64 .MOVZ (.gpr 0) 2 0) := rfl

theorem decode_f100193f :
    Arm64.decode 0xf100193f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) := rfl

theorem decode_d280014a :
    Arm64.decode 0xd280014a = some (.moveWide .W64 .MOVZ (.gpr 10) 10 0) := rfl

theorem decode_9a800140 :
    Arm64.decode 0x9a800140 = some (.condSelect .W64 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) := rfl

theorem decode_d2810041 :
    Arm64.decode 0xd2810041 = some (.moveWide .W64 .MOVZ (.gpr 1) 2050 0) := rfl

theorem decode_b26d0021 :
    Arm64.decode 0xb26d0021 = some (.logicalImm .W64 .ORR (.gpr 1) (.gpr 1) 524288) := rfl

theorem decode_d2800002 :
    Arm64.decode 0xd2800002 = some (.moveWide .W64 .MOVZ (.gpr 2) 0 0) := rfl

theorem decode_d28018c8 :
    Arm64.decode 0xd28018c8 = some (.moveWide .W64 .MOVZ (.gpr 8) 198 0) := rfl

theorem decode_d4000001 :
    Arm64.decode 0xd4000001 = some (.system false 0) := rfl

theorem decode_b13ffc1f :
    Arm64.decode 0xb13ffc1f = some (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) := rfl

theorem decode_54000922 :
    Arm64.decode 0x54000922 = some (.bCond .CS 292) := rfl

theorem decode_aa0003f6 :
    Arm64.decode 0xaa0003f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_54000161 :
    Arm64.decode 0x54000161 = some (.bCond .NE 44) := rfl

theorem decode_52800029 :
    Arm64.decode 0x52800029 = some (.moveWide .W32 .MOVZ (.gpr 9) 1 0) := rfl

theorem decode_b9008be9 :
    Arm64.decode 0xb9008be9 = some (.str .W32 (.gpr 9) (.Offset .sp 136)) := rfl

theorem decode_aa1603e0 :
    Arm64.decode 0xaa1603e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_d2800521 :
    Arm64.decode 0xd2800521 = some (.moveWide .W64 .MOVZ (.gpr 1) 41 0) := rfl

theorem decode_d2800342 :
    Arm64.decode 0xd2800342 = some (.moveWide .W64 .MOVZ (.gpr 2) 26 0) := rfl

theorem decode_910223e3 :
    Arm64.decode 0x910223e3 = some (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) := rfl

theorem decode_d2800084 :
    Arm64.decode 0xd2800084 = some (.moveWide .W64 .MOVZ (.gpr 4) 4 0) := rfl

theorem decode_d2801a08 :
    Arm64.decode 0xd2801a08 = some (.moveWide .W64 .MOVZ (.gpr 8) 208 0) := rfl

theorem decode_350006c0 :
    Arm64.decode 0x350006c0 = some (.cbz .W32 true (.gpr 0) 216) := rfl

theorem decode_52a00809 :
    Arm64.decode 0x52a00809 = some (.moveWide .W32 .MOVZ (.gpr 9) 64 16) := rfl

theorem decode_d2800021 :
    Arm64.decode 0xd2800021 = some (.moveWide .W64 .MOVZ (.gpr 1) 1 0) := rfl

theorem decode_d2800102 :
    Arm64.decode 0xd2800102 = some (.moveWide .W64 .MOVZ (.gpr 2) 8 0) := rfl

theorem decode_d28000e2 :
    Arm64.decode 0xd28000e2 = some (.moveWide .W64 .MOVZ (.gpr 2) 7 0) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_910203e2 :
    Arm64.decode 0x910203e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := rfl

theorem decode_97ffff77 :
    Arm64.decode 0x97ffff77 = some (.bl (-548)) := rfl

theorem decode_f94043e2 :
    Arm64.decode 0xf94043e2 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) := rfl

theorem decode_d2801908 :
    Arm64.decode 0xd2801908 = some (.moveWide .W64 .MOVZ (.gpr 8) 200 0) := rfl

theorem decode_54000362 :
    Arm64.decode 0x54000362 = some (.bCond .CS 108) := rfl

theorem decode_d2800409 :
    Arm64.decode 0xd2800409 = some (.moveWide .W64 .MOVZ (.gpr 9) 32 0) := rfl

theorem decode_b90083e9 :
    Arm64.decode 0xb90083e9 = some (.str .W32 (.gpr 9) (.Offset .sp 128)) := rfl

theorem decode_d2801988 :
    Arm64.decode 0xd2801988 = some (.moveWide .W64 .MOVZ (.gpr 8) 204 0) := rfl

theorem decode_54000242 :
    Arm64.decode 0x54000242 = some (.bCond .CS 72) := rfl

theorem decode_d280050a :
    Arm64.decode 0xd280050a = some (.moveWide .W64 .MOVZ (.gpr 10) 40 0) := rfl

theorem decode_9b0a4d37 :
    Arm64.decode 0x9b0a4d37 = some (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) := rfl

theorem decode_910042f7 :
    Arm64.decode 0x910042f7 = some (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) := rfl

theorem decode_f90002f6 :
    Arm64.decode 0xf90002f6 = some (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) := rfl

theorem decode_910022e1 :
    Arm64.decode 0x910022e1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) := rfl

theorem decode_910183e0 :
    Arm64.decode 0x910183e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) := rfl

theorem decode_97ffff7b :
    Arm64.decode 0x97ffff7b = some (.bl (-532)) := rfl

theorem decode_91000529 :
    Arm64.decode 0x91000529 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_f9000669 :
    Arm64.decode 0xf9000669 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) := rfl

theorem decode_910022a1 :
    Arm64.decode 0x910022a1 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) := rfl

theorem decode_97ffff74 :
    Arm64.decode 0x97ffff74 = some (.bl (-560)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_14000007 :
    Arm64.decode 0x14000007 = some (.b 28) := rfl

theorem decode_f90006b6 :
    Arm64.decode 0xf90006b6 = some (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) := rfl

theorem decode_d2800728 :
    Arm64.decode 0xd2800728 = some (.moveWide .W64 .MOVZ (.gpr 8) 57 0) := rfl

theorem decode_f9000aa0 :
    Arm64.decode 0xf9000aa0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 21) 16)) := rfl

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

theorem decode_54000ce2 :
    Arm64.decode 0x54000ce2 = some (.bCond .CS 412) := rfl

theorem decode_52800040 :
    Arm64.decode 0x52800040 = some (.moveWide .W32 .MOVZ (.gpr 0) 2 0) := rfl

theorem decode_528003ca :
    Arm64.decode 0x528003ca = some (.moveWide .W32 .MOVZ (.gpr 10) 30 0) := rfl

theorem decode_1a800140 :
    Arm64.decode 0x1a800140 = some (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) := rfl

theorem decode_52800041 :
    Arm64.decode 0x52800041 = some (.moveWide .W32 .MOVZ (.gpr 1) 2 0) := rfl

theorem decode_52800002 :
    Arm64.decode 0x52800002 = some (.moveWide .W32 .MOVZ (.gpr 2) 0 0) := rfl

theorem decode_94002121 :
    Arm64.decode 0x94002121 = some (.bl 33924) := rfl

theorem decode_37f80ae0 :
    Arm64.decode 0x37f80ae0 = some (.tbz .W32 true (.gpr 0) 31 348) := rfl

theorem decode_2a0003f6 :
    Arm64.decode 0x2a0003f6 = some (.logicalShift .W32 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f90033f6 :
    Arm64.decode 0xf90033f6 = some (.str .X64 (.gpr 22) (.Offset .sp 96)) := rfl

theorem decode_d2800089 :
    Arm64.decode 0xd2800089 = some (.moveWide .W64 .MOVZ (.gpr 9) 4 0) := rfl

theorem decode_f90037e9 :
    Arm64.decode 0xf90037e9 = some (.str .X64 (.gpr 9) (.Offset .sp 104)) := rfl

theorem decode_f9003be9 :
    Arm64.decode 0xf9003be9 = some (.str .X64 (.gpr 9) (.Offset .sp 112)) := rfl

theorem decode_9101e3e1 :
    Arm64.decode 0x9101e3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) := rfl

theorem decode_97ffff7f :
    Arm64.decode 0x97ffff7f = some (.bl (-516)) := rfl

theorem decode_b5000920 :
    Arm64.decode 0xb5000920 = some (.cbz .W64 true (.gpr 0) 292) := rfl

theorem decode_f9403fe9 :
    Arm64.decode 0xf9403fe9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 120)) := rfl

theorem decode_b50008e9 :
    Arm64.decode 0xb50008e9 = some (.cbz .W64 true (.gpr 9) 284) := rfl

theorem decode_d2800049 :
    Arm64.decode 0xd2800049 = some (.moveWide .W64 .MOVZ (.gpr 9) 2 0) := rfl

theorem decode_d2800029 :
    Arm64.decode 0xd2800029 = some (.moveWide .W64 .MOVZ (.gpr 9) 1 0) := rfl

theorem decode_97ffff75 :
    Arm64.decode 0x97ffff75 = some (.bl (-556)) := rfl

theorem decode_b50007e0 :
    Arm64.decode 0xb50007e0 = some (.cbz .W64 true (.gpr 0) 252) := rfl

theorem decode_b50007a9 :
    Arm64.decode 0xb50007a9 = some (.cbz .W64 true (.gpr 9) 244) := rfl

theorem decode_54000141 :
    Arm64.decode 0x54000141 = some (.bCond .NE 40) := rfl

theorem decode_52800521 :
    Arm64.decode 0x52800521 = some (.moveWide .W32 .MOVZ (.gpr 1) 41 0) := rfl

theorem decode_52800362 :
    Arm64.decode 0x52800362 = some (.moveWide .W32 .MOVZ (.gpr 2) 27 0) := rfl

theorem decode_52800084 :
    Arm64.decode 0x52800084 = some (.moveWide .W32 .MOVZ (.gpr 4) 4 0) := rfl

theorem decode_940020fc :
    Arm64.decode 0x940020fc = some (.bl 33776) := rfl

theorem decode_35000620 :
    Arm64.decode 0x35000620 = some (.cbz .W32 true (.gpr 0) 196) := rfl

theorem decode_52800009 :
    Arm64.decode 0x52800009 = some (.moveWide .W32 .MOVZ (.gpr 9) 0 0) := rfl

theorem decode_72a00809 :
    Arm64.decode 0x72a00809 = some (.moveWide .W32 .MOVK (.gpr 9) 64 16) := rfl

theorem decode_529fffe1 :
    Arm64.decode 0x529fffe1 = some (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) := rfl

theorem decode_52820042 :
    Arm64.decode 0x52820042 = some (.moveWide .W32 .MOVZ (.gpr 2) 4098 0) := rfl

theorem decode_940020f2 :
    Arm64.decode 0x940020f2 = some (.bl 33736) := rfl

theorem decode_52820022 :
    Arm64.decode 0x52820022 = some (.moveWide .W32 .MOVZ (.gpr 2) 4097 0) := rfl

theorem decode_940020ec :
    Arm64.decode 0x940020ec = some (.bl 33712) := rfl

theorem decode_97ffff63 :
    Arm64.decode 0x97ffff63 = some (.bl (-628)) := rfl

theorem decode_940020e1 :
    Arm64.decode 0x940020e1 = some (.bl 33668) := rfl

theorem decode_37f80320 :
    Arm64.decode 0x37f80320 = some (.tbz .W32 true (.gpr 0) 31 100) := rfl

theorem decode_52800409 :
    Arm64.decode 0x52800409 = some (.moveWide .W32 .MOVZ (.gpr 9) 32 0) := rfl

theorem decode_940020d7 :
    Arm64.decode 0x940020d7 = some (.bl 33628) := rfl

theorem decode_37f80240 :
    Arm64.decode 0x37f80240 = some (.tbz .W32 true (.gpr 0) 31 72) := rfl

theorem decode_97ffff6f :
    Arm64.decode 0x97ffff6f = some (.bl (-580)) := rfl

theorem decode_97ffff68 :
    Arm64.decode 0x97ffff68 = some (.bl (-608)) := rfl

theorem decode_14000006 :
    Arm64.decode 0x14000006 = some (.b 24) := rfl

theorem decode_940020b0 :
    Arm64.decode 0x940020b0 = some (.bl 33472) := rfl

theorem decode_b90012a0 :
    Arm64.decode 0xb90012a0 = some (.str .W32 (.gpr 0) (.Offset (.gpr 21) 16)) := rfl

theorem decode_90000070 :
    Arm64.decode 0x90000070 = some (.adr true (.gpr 16) 49152) := rfl

theorem decode_f9405210 :
    Arm64.decode 0xf9405210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 160)) := rfl

theorem decode_d61f0200 :
    Arm64.decode 0xd61f0200 = some (.br (.gpr 16)) := rfl

theorem decode_f9404e10 :
    Arm64.decode 0xf9404e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 152)) := rfl

theorem decode_f9404a10 :
    Arm64.decode 0xf9404a10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 144)) := rfl

theorem decode_f9404610 :
    Arm64.decode 0xf9404610 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 136)) := rfl

theorem decode_f9402e10 :
    Arm64.decode 0xf9402e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) := rfl

theorem decode_54000c82 :
    Arm64.decode 0x54000c82 = some (.bCond .CS 400) := rfl

theorem decode_97ffff64 :
    Arm64.decode 0x97ffff64 = some (.bl (-624)) := rfl

theorem decode_35000b60 :
    Arm64.decode 0x35000b60 = some (.cbz .W32 true (.gpr 0) 364) := rfl

theorem decode_f90012a9 :
    Arm64.decode 0xf90012a9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 21) 32)) := rfl

theorem decode_528002ea :
    Arm64.decode 0x528002ea = some (.moveWide .W32 .MOVZ (.gpr 10) 23 0) := rfl

theorem decode_52800222 :
    Arm64.decode 0x52800222 = some (.moveWide .W32 .MOVZ (.gpr 2) 17 0) := rfl

theorem decode_940003a1 :
    Arm64.decode 0x940003a1 = some (.bl 3716) := rfl

theorem decode_b100041f :
    Arm64.decode 0xb100041f = some (.addSubImm .W64 .ADDS .xzr (.gpr 0) 1 false) := rfl

theorem decode_540009a0 :
    Arm64.decode 0x540009a0 = some (.bCond .EQ 308) := rfl

theorem decode_528ccfc1 :
    Arm64.decode 0x528ccfc1 = some (.moveWide .W32 .MOVZ (.gpr 1) 26238 0) := rfl

theorem decode_72b00081 :
    Arm64.decode 0x72b00081 = some (.moveWide .W32 .MOVK (.gpr 1) 32772 16) := rfl

theorem decode_910223e2 :
    Arm64.decode 0x910223e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 136 false) := rfl

theorem decode_9400039b :
    Arm64.decode 0x9400039b = some (.bl 3692) := rfl

theorem decode_35000820 :
    Arm64.decode 0x35000820 = some (.cbz .W32 true (.gpr 0) 260) := rfl

theorem decode_91002001 :
    Arm64.decode 0x91002001 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) := rfl

theorem decode_97ffff57 :
    Arm64.decode 0x97ffff57 = some (.bl (-676)) := rfl

theorem decode_9400038e :
    Arm64.decode 0x9400038e = some (.bl 3640) := rfl

theorem decode_94000384 :
    Arm64.decode 0x94000384 = some (.bl 3600) := rfl

theorem decode_9400037e :
    Arm64.decode 0x9400037e = some (.bl 3576) := rfl

theorem decode_97ffff50 :
    Arm64.decode 0x97ffff50 = some (.bl (-704)) := rfl

theorem decode_94000379 :
    Arm64.decode 0x94000379 = some (.bl 3556) := rfl

theorem decode_35000320 :
    Arm64.decode 0x35000320 = some (.cbz .W32 true (.gpr 0) 100) := rfl

theorem decode_94000375 :
    Arm64.decode 0x94000375 = some (.bl 3540) := rfl

theorem decode_35000240 :
    Arm64.decode 0x35000240 = some (.cbz .W32 true (.gpr 0) 72) := rfl

theorem decode_97ffff58 :
    Arm64.decode 0x97ffff58 = some (.bl (-672)) := rfl

theorem decode_97ffff51 :
    Arm64.decode 0x97ffff51 = some (.bl (-700)) := rfl

theorem decode_14000008 :
    Arm64.decode 0x14000008 = some (.b 32) := rfl

theorem decode_94000363 :
    Arm64.decode 0x94000363 = some (.bl 3468) := rfl

theorem decode_94000364 :
    Arm64.decode 0x94000364 = some (.bl 3472) := rfl

theorem decode_b9001aa0 :
    Arm64.decode 0xb9001aa0 = some (.str .W32 (.gpr 0) (.Offset (.gpr 21) 24)) := rfl

theorem decode_b0000010 :
    Arm64.decode 0xb0000010 = some (.adr true (.gpr 16) 4096) := rfl

theorem decode_f9462610 :
    Arm64.decode 0xf9462610 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3144)) := rfl

theorem decode_f9462210 :
    Arm64.decode 0xf9462210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3136)) := rfl

theorem decode_f9460a10 :
    Arm64.decode 0xf9460a10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3088)) := rfl

theorem decode_f9461210 :
    Arm64.decode 0xf9461210 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3104)) := rfl

theorem decode_f9460e10 :
    Arm64.decode 0xf9460e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) := rfl

theorem decode_f945fa10 :
    Arm64.decode 0xf945fa10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) := rfl

theorem decode_f9461610 :
    Arm64.decode 0xf9461610 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3112)) := rfl

end Quic.ShellUDP.Bind.ARM64
