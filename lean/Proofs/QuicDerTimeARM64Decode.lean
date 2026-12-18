import Expected.QuicDerTimeARM64Program
namespace Quic.DerTime.ARM64
open Arm64

theorem decode_a9b67bfd :
    Arm64.decode 0xa9b67bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-160))) := rfl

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

theorem decode_aa0203f8 :
    Arm64.decode 0xaa0203f8 = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_f9400037 :
    Arm64.decode 0xf9400037 = some (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 1) 0)) := rfl

theorem decode_a940a829 :
    Arm64.decode 0xa940a829 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 1) 8)) := rfl

theorem decode_8b090013 :
    Arm64.decode 0x8b090013 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 0) (.gpr 9) .LSL 0) := rfl

theorem decode_cb09014a :
    Arm64.decode 0xcb09014a = some (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_f1005eff :
    Arm64.decode 0xf1005eff = some (.addSubImm .W64 .SUBS .xzr (.gpr 23) 23 false) := rfl

theorem decode_540000e0 :
    Arm64.decode 0x540000e0 = some (.bCond .EQ 28) := rfl

theorem decode_f10062ff :
    Arm64.decode 0xf10062ff = some (.addSubImm .W64 .SUBS .xzr (.gpr 23) 24 false) := rfl

theorem decode_54000ee1 :
    Arm64.decode 0x54000ee1 = some (.bCond .NE 476) := rfl

theorem decode_f1003d5f :
    Arm64.decode 0xf1003d5f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 15 false) := rfl

theorem decode_54000ea1 :
    Arm64.decode 0x54000ea1 = some (.bCond .NE 468) := rfl

theorem decode_d2800094 :
    Arm64.decode 0xd2800094 = some (.moveWide .W64 .MOVZ (.gpr 20) 4 0) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_f100355f :
    Arm64.decode 0xf100355f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 13 false) := rfl

theorem decode_54000e21 :
    Arm64.decode 0x54000e21 = some (.bCond .NE 452) := rfl

theorem decode_d2800054 :
    Arm64.decode 0xd2800054 = some (.moveWide .W64 .MOVZ (.gpr 20) 2 0) := rfl

theorem decode_8b0a0269 :
    Arm64.decode 0x8b0a0269 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 10) .LSL 0) := rfl

theorem decode_385ff129 :
    Arm64.decode 0x385ff129 = some (.ldr .W32 .B8 false (.gpr 9) (.UnscaledOffset (.gpr 9) (-1))) := rfl

theorem decode_7101693f :
    Arm64.decode 0x7101693f = some (.addSubImm .W32 .SUBS .xzr (.gpr 9) 90 false) := rfl

theorem decode_54000d81 :
    Arm64.decode 0x54000d81 = some (.bCond .NE 432) := rfl

theorem decode_9101c3f5 :
    Arm64.decode 0x9101c3f5 = some (.addSubImm .W64 .ADD (.gpr 21) .sp 112 false) := rfl

theorem decode_910283f6 :
    Arm64.decode 0x910283f6 = some (.addSubImm .W64 .ADD (.gpr 22) .sp 160 false) := rfl

theorem decode_39400269 :
    Arm64.decode 0x39400269 = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 0)) := rfl

theorem decode_3901a3e9 :
    Arm64.decode 0x3901a3e9 = some (.str .B8 (.gpr 9) (.Offset .sp 104)) := rfl

theorem decode_39400669 :
    Arm64.decode 0x39400669 = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 1)) := rfl

theorem decode_3901a7e9 :
    Arm64.decode 0x3901a7e9 = some (.str .B8 (.gpr 9) (.Offset .sp 105)) := rfl

theorem decode_f100129f :
    Arm64.decode 0xf100129f = some (.addSubImm .W64 .SUBS .xzr (.gpr 20) 4 false) := rfl

theorem decode_540000a1 :
    Arm64.decode 0x540000a1 = some (.bCond .NE 20) := rfl

theorem decode_39400a69 :
    Arm64.decode 0x39400a69 = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 2)) := rfl

theorem decode_3901abe9 :
    Arm64.decode 0x3901abe9 = some (.str .B8 (.gpr 9) (.Offset .sp 106)) := rfl

theorem decode_39400e69 :
    Arm64.decode 0x39400e69 = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 3)) := rfl

theorem decode_3901afe9 :
    Arm64.decode 0x3901afe9 = some (.str .B8 (.gpr 9) (.Offset .sp 107)) := rfl

theorem decode_f90033f4 :
    Arm64.decode 0xf90033f4 = some (.str .X64 (.gpr 20) (.Offset .sp 96)) := rfl

theorem decode_9101a3e0 :
    Arm64.decode 0x9101a3e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 104 false) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_aa1503e2 :
    Arm64.decode 0xaa1503e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_97ffffc5 :
    Arm64.decode 0x97ffffc5 = some (.bl (-236)) := rfl

theorem decode_8b140273 :
    Arm64.decode 0x8b140273 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 20) .LSL 0) := rfl

theorem decode_910022b5 :
    Arm64.decode 0x910022b5 = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 8 false) := rfl

theorem decode_eb1602bf :
    Arm64.decode 0xeb1602bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0) := rfl

theorem decode_54fffda1 :
    Arm64.decode 0x54fffda1 = some (.bCond .NE (-76)) := rfl

theorem decode_f9403bf4 :
    Arm64.decode 0xf9403bf4 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset .sp 112)) := rfl

theorem decode_b100069f :
    Arm64.decode 0xb100069f = some (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) := rfl

theorem decode_54000a60 :
    Arm64.decode 0x54000a60 = some (.bCond .EQ 332) := rfl

theorem decode_f100ca9f :
    Arm64.decode 0xf100ca9f = some (.addSubImm .W64 .SUBS .xzr (.gpr 20) 50 false) := rfl

theorem decode_54000042 :
    Arm64.decode 0x54000042 = some (.bCond .CS 8) := rfl

theorem decode_91019294 :
    Arm64.decode 0x91019294 = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 100 false) := rfl

theorem decode_911db294 :
    Arm64.decode 0x911db294 = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1900 false) := rfl

theorem decode_b4000994 :
    Arm64.decode 0xb4000994 = some (.cbz .W64 false (.gpr 20) 304) := rfl

theorem decode_a947dbf5 :
    Arm64.decode 0xa947dbf5 = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 120)) := rfl

theorem decode_d10006a9 :
    Arm64.decode 0xd10006a9 = some (.addSubImm .W64 .SUB (.gpr 9) (.gpr 21) 1 false) := rfl

theorem decode_f1002d3f :
    Arm64.decode 0xf1002d3f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 11 false) := rfl

theorem decode_54000908 :
    Arm64.decode 0x54000908 = some (.bCond .HI 288) := rfl

theorem decode_b40008f6 :
    Arm64.decode 0xb40008f6 = some (.cbz .W64 false (.gpr 22) 284) := rfl

theorem decode_f1000abf :
    Arm64.decode 0xf1000abf = some (.addSubImm .W64 .SUBS .xzr (.gpr 21) 2 false) := rfl

theorem decode_540000a0 :
    Arm64.decode 0x540000a0 = some (.bCond .EQ 20) := rfl

theorem decode_ca550ea9 :
    Arm64.decode 0xca550ea9 = some (.logicalShift .W64 .EOR (.gpr 9) (.gpr 21) (.gpr 21) .LSR 3) := rfl

theorem decode_92400129 :
    Arm64.decode 0x92400129 = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 1) := rfl

theorem decode_91007929 :
    Arm64.decode 0x91007929 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 30 false) := rfl

theorem decode_14000009 :
    Arm64.decode 0x14000009 = some (.b 36) := rfl

theorem decode_d2800c89 :
    Arm64.decode 0xd2800c89 = some (.moveWide .W64 .MOVZ (.gpr 9) 100 0) := rfl

theorem decode_9ac90a8a :
    Arm64.decode 0x9ac90a8a = some (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 20) (.gpr 9)) := rfl

theorem decode_9b09d14b :
    Arm64.decode 0x9b09d14b = some (.dataProc3 .W64 .MSUB (.gpr 11) (.gpr 10) (.gpr 9) (.gpr 20)) := rfl

theorem decode_f100017f :
    Arm64.decode 0xf100017f = some (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0 false) := rfl

theorem decode_9a94014a :
    Arm64.decode 0x9a94014a = some (.condSelect .W64 .CSEL (.gpr 10) (.gpr 10) (.gpr 20) .EQ) := rfl

theorem decode_f240055f :
    Arm64.decode 0xf240055f = some (.logicalImm .W64 .ANDS .xzr (.gpr 10) 3) := rfl

theorem decode_9a9f17e9 :
    Arm64.decode 0x9a9f17e9 = some (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .NE) := rfl

theorem decode_91007129 :
    Arm64.decode 0x91007129 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 28 false) := rfl

theorem decode_eb0902df :
    Arm64.decode 0xeb0902df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0) := rfl

theorem decode_540006e8 :
    Arm64.decode 0x540006e8 = some (.bCond .HI 220) := rfl

theorem decode_a948abe9 :
    Arm64.decode 0xa948abe9 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 136)) := rfl

theorem decode_f9404feb :
    Arm64.decode 0xf9404feb = some (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 152)) := rfl

theorem decode_f1005d3f :
    Arm64.decode 0xf1005d3f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 23 false) := rfl

theorem decode_54000668 :
    Arm64.decode 0x54000668 = some (.bCond .HI 204) := rfl

theorem decode_f100ed5f :
    Arm64.decode 0xf100ed5f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 59 false) := rfl

theorem decode_54000628 :
    Arm64.decode 0x54000628 = some (.bCond .HI 196) := rfl

theorem decode_f100ed7f :
    Arm64.decode 0xf100ed7f = some (.addSubImm .W64 .SUBS .xzr (.gpr 11) 59 false) := rfl

theorem decode_540005e8 :
    Arm64.decode 0x540005e8 = some (.bCond .HI 188) := rfl

theorem decode_d281c20c :
    Arm64.decode 0xd281c20c = some (.moveWide .W64 .MOVZ (.gpr 12) 3600 0) := rfl

theorem decode_9b0c2d37 :
    Arm64.decode 0x9b0c2d37 = some (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 12) (.gpr 11)) := rfl

theorem decode_d280078c :
    Arm64.decode 0xd280078c = some (.moveWide .W64 .MOVZ (.gpr 12) 60 0) := rfl

theorem decode_9b0c5d57 :
    Arm64.decode 0x9b0c5d57 = some (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 10) (.gpr 12) (.gpr 23)) := rfl

theorem decode_9a9f87e9 :
    Arm64.decode 0x9a9f87e9 = some (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .HI) := rfl

theorem decode_cb090294 :
    Arm64.decode 0xcb090294 = some (.addSubShift .W64 .SUB (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) := rfl

theorem decode_d2803209 :
    Arm64.decode 0xd2803209 = some (.moveWide .W64 .MOVZ (.gpr 9) 400 0) := rfl

theorem decode_910026ac :
    Arm64.decode 0x910026ac = some (.addSubImm .W64 .ADD (.gpr 12) (.gpr 21) 9 false) := rfl

theorem decode_d280018d :
    Arm64.decode 0xd280018d = some (.moveWide .W64 .MOVZ (.gpr 13) 12 0) := rfl

theorem decode_9acd098e :
    Arm64.decode 0x9acd098e = some (.dataProc2 .W64 .UDIV (.gpr 14) (.gpr 12) (.gpr 13)) := rfl

theorem decode_9b0db1cc :
    Arm64.decode 0x9b0db1cc = some (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 14) (.gpr 13) (.gpr 12)) := rfl

theorem decode_d280132d :
    Arm64.decode 0xd280132d = some (.moveWide .W64 .MOVZ (.gpr 13) 153 0) := rfl

theorem decode_9b0d7d8c :
    Arm64.decode 0x9b0d7d8c = some (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr) := rfl

theorem decode_9100098c :
    Arm64.decode 0x9100098c = some (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 2 false) := rfl

theorem decode_d28000ad :
    Arm64.decode 0xd28000ad = some (.moveWide .W64 .MOVZ (.gpr 13) 5 0) := rfl

theorem decode_9acd098c :
    Arm64.decode 0x9acd098c = some (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 13)) := rfl

theorem decode_8b16018c :
    Arm64.decode 0x8b16018c = some (.addSubShift .W64 .ADD (.gpr 12) (.gpr 12) (.gpr 22) .LSL 0) := rfl

theorem decode_d100058c :
    Arm64.decode 0xd100058c = some (.addSubImm .W64 .SUB (.gpr 12) (.gpr 12) 1 false) := rfl

theorem decode_d2802dad :
    Arm64.decode 0xd2802dad = some (.moveWide .W64 .MOVZ (.gpr 13) 365 0) := rfl

theorem decode_9b0d7d6e :
    Arm64.decode 0x9b0d7d6e = some (.dataProc3 .W64 .MADD (.gpr 14) (.gpr 11) (.gpr 13) .xzr) := rfl

theorem decode_8b4b09ce :
    Arm64.decode 0x8b4b09ce = some (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 11) .LSR 2) := rfl

theorem decode_d2800c8d :
    Arm64.decode 0xd2800c8d = some (.moveWide .W64 .MOVZ (.gpr 13) 100 0) := rfl

theorem decode_9acd096f :
    Arm64.decode 0x9acd096f = some (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 11) (.gpr 13)) := rfl

theorem decode_cb0f01ce :
    Arm64.decode 0xcb0f01ce = some (.addSubShift .W64 .SUB (.gpr 14) (.gpr 14) (.gpr 15) .LSL 0) := rfl

theorem decode_8b0c01ce :
    Arm64.decode 0x8b0c01ce = some (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 12) .LSL 0) := rfl

theorem decode_d287562d :
    Arm64.decode 0xd287562d = some (.moveWide .W64 .MOVZ (.gpr 13) 15025 0) := rfl

theorem decode_f2a0004d :
    Arm64.decode 0xf2a0004d = some (.moveWide .W64 .MOVK (.gpr 13) 2 16) := rfl

theorem decode_f2c0000d :
    Arm64.decode 0xf2c0000d = some (.moveWide .W64 .MOVK (.gpr 13) 0 32) := rfl

theorem decode_f2e0000d :
    Arm64.decode 0xf2e0000d = some (.moveWide .W64 .MOVK (.gpr 13) 0 48) := rfl

theorem decode_9b0d7d4f :
    Arm64.decode 0x9b0d7d4f = some (.dataProc3 .W64 .MADD (.gpr 15) (.gpr 10) (.gpr 13) .xzr) := rfl

theorem decode_8b0e01ef :
    Arm64.decode 0x8b0e01ef = some (.addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 14) .LSL 0) := rfl

theorem decode_d29f4d8d :
    Arm64.decode 0xd29f4d8d = some (.moveWide .W64 .MOVZ (.gpr 13) 64108 0) := rfl

theorem decode_f2a0014d :
    Arm64.decode 0xf2a0014d = some (.moveWide .W64 .MOVK (.gpr 13) 10 16) := rfl

theorem decode_cb0d01ef :
    Arm64.decode 0xcb0d01ef = some (.addSubShift .W64 .SUB (.gpr 15) (.gpr 15) (.gpr 13) .LSL 0) := rfl

theorem decode_d28a300d :
    Arm64.decode 0xd28a300d = some (.moveWide .W64 .MOVZ (.gpr 13) 20864 0) := rfl

theorem decode_f2a0002d :
    Arm64.decode 0xf2a0002d = some (.moveWide .W64 .MOVK (.gpr 13) 1 16) := rfl

theorem decode_9b0d5de0 :
    Arm64.decode 0x9b0d5de0 = some (.dataProc3 .W64 .MADD (.gpr 0) (.gpr 15) (.gpr 13) (.gpr 23)) := rfl

theorem decode_d2800029 :
    Arm64.decode 0xd2800029 = some (.moveWide .W64 .MOVZ (.gpr 9) 1 0) := rfl

theorem decode_14000003 :
    Arm64.decode 0x14000003 = some (.b 12) := rfl

theorem decode_d2800009 :
    Arm64.decode 0xd2800009 = some (.moveWide .W64 .MOVZ (.gpr 9) 0 0) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_a9000309 :
    Arm64.decode 0xa9000309 = some (.stp .W64 (.gpr 9) (.gpr 0) (.Offset (.gpr 24) 0)) := rfl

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

theorem decode_a8ca7bfd :
    Arm64.decode 0xa8ca7bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 160)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.DerTime.ARM64
