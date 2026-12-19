import Expected.QuicFrameStreamARM64Program
namespace Quic.FrameStream.ARM64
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

theorem decode_aa0203f4 :
    Arm64.decode 0xaa0203f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_aa0303f5 :
    Arm64.decode 0xaa0303f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 3) .LSL 0) := rfl

theorem decode_a9402428 :
    Arm64.decode 0xa9402428 = some (.ldp .W64 false (.gpr 8) (.gpr 9) (.Offset (.gpr 1) 0)) := rfl

theorem decode_a9415821 :
    Arm64.decode 0xa9415821 = some (.ldp .W64 false (.gpr 1) (.gpr 22) (.Offset (.gpr 1) 16)) := rfl

theorem decode_f90023e8 :
    Arm64.decode 0xf90023e8 = some (.str .X64 (.gpr 8) (.Offset .sp 64)) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_910123e2 :
    Arm64.decode 0x910123e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) := rfl

theorem decode_d280010a :
    Arm64.decode 0xd280010a = some (.moveWide .W64 .MOVZ (.gpr 10) 8 0) := rfl

theorem decode_d2800006 :
    Arm64.decode 0xd2800006 = some (.moveWide .W64 .MOVZ (.gpr 6) 0 0) := rfl

theorem decode_ea0a02df :
    Arm64.decode 0xea0a02df = some (.logicalShift .W64 .ANDS .xzr (.gpr 22) (.gpr 10) .LSL 0) := rfl

theorem decode_54000260 :
    Arm64.decode 0x54000260 = some (.bCond .EQ 76) := rfl

theorem decode_eb01013f :
    Arm64.decode 0xeb01013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0) := rfl

theorem decode_54000522 :
    Arm64.decode 0x54000522 = some (.bCond .CS 164) := rfl

theorem decode_38696803 :
    Arm64.decode 0x38696803 = some (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)) := rfl

theorem decode_d346fc66 :
    Arm64.decode 0xd346fc66 = some (.bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63) := rfl

theorem decode_d2800024 :
    Arm64.decode 0xd2800024 = some (.moveWide .W64 .MOVZ (.gpr 4) 1 0) := rfl

theorem decode_9ac62084 :
    Arm64.decode 0x9ac62084 = some (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6)) := rfl

theorem decode_cb090025 :
    Arm64.decode 0xcb090025 = some (.addSubShift .W64 .SUB (.gpr 5) (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_eb0400bf :
    Arm64.decode 0xeb0400bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0) := rfl

theorem decode_54000443 :
    Arm64.decode 0x54000443 = some (.bCond .CC 136) := rfl

theorem decode_8b040124 :
    Arm64.decode 0x8b040124 = some (.addSubShift .W64 .ADD (.gpr 4) (.gpr 9) (.gpr 4) .LSL 0) := rfl

theorem decode_92401466 :
    Arm64.decode 0x92401466 = some (.logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63) := rfl

theorem decode_91000529 :
    Arm64.decode 0x91000529 = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_eb04013f :
    Arm64.decode 0xeb04013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 4) .LSL 0) := rfl

theorem decode_540000a2 :
    Arm64.decode 0x540000a2 = some (.bCond .CS 20) := rfl

theorem decode_aa062066 :
    Arm64.decode 0xaa062066 = some (.logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8) := rfl

theorem decode_17fffffb :
    Arm64.decode 0x17fffffb = some (.b (-20)) := rfl

theorem decode_f9000046 :
    Arm64.decode 0xf9000046 = some (.str .X64 (.gpr 6) (.Offset (.gpr 2) 0)) := rfl

theorem decode_91002042 :
    Arm64.decode 0x91002042 = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 8 false) := rfl

theorem decode_d341fd4a :
    Arm64.decode 0xd341fd4a = some (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 1 63) := rfl

theorem decode_f100055f :
    Arm64.decode 0xf100055f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 1 false) := rfl

theorem decode_54fffce1 :
    Arm64.decode 0x54fffce1 = some (.bCond .NE (-100)) := rfl

theorem decode_cb090028 :
    Arm64.decode 0xcb090028 = some (.addSubShift .W64 .SUB (.gpr 8) (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_f9402feb :
    Arm64.decode 0xf9402feb = some (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 88)) := rfl

theorem decode_eb08017f :
    Arm64.decode 0xeb08017f = some (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 8) .LSL 0) := rfl

theorem decode_54000208 :
    Arm64.decode 0x54000208 = some (.bCond .HI 64) := rfl

theorem decode_f27f02df :
    Arm64.decode 0xf27f02df = some (.logicalImm .W64 .ANDS .xzr (.gpr 22) 2) := rfl

theorem decode_9a8b010b :
    Arm64.decode 0x9a8b010b = some (.condSelect .W64 .CSEL (.gpr 11) (.gpr 8) (.gpr 11) .EQ) := rfl

theorem decode_f9002feb :
    Arm64.decode 0xf9002feb = some (.str .X64 (.gpr 11) (.Offset .sp 88)) := rfl

theorem decode_8b0b0137 :
    Arm64.decode 0x8b0b0137 = some (.addSubShift .W64 .ADD (.gpr 23) (.gpr 9) (.gpr 11) .LSL 0) := rfl

theorem decode_92400928 :
    Arm64.decode 0x92400928 = some (.logicalImm .W64 .AND (.gpr 8) (.gpr 9) 7) := rfl

theorem decode_924002ca :
    Arm64.decode 0x924002ca = some (.logicalImm .W64 .AND (.gpr 10) (.gpr 22) 1) := rfl

theorem decode_a9062be8 :
    Arm64.decode 0xa9062be8 = some (.stp .W64 (.gpr 8) (.gpr 10) (.Offset .sp 96)) := rfl

theorem decode_927df129 :
    Arm64.decode 0x927df129 = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_910103e1 :
    Arm64.decode 0x910103e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) := rfl

theorem decode_8b090282 :
    Arm64.decode 0x8b090282 = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 20) (.gpr 9) .LSL 0) := rfl

theorem decode_aa1503e3 :
    Arm64.decode 0xaa1503e3 = some (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_97fff54c :
    Arm64.decode 0x97fff54c = some (.bl (-10960)) := rfl

theorem decode_f90006b7 :
    Arm64.decode 0xf90006b7 = some (.str .X64 (.gpr 23) (.Offset (.gpr 21) 8)) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_d2800040 :
    Arm64.decode 0xd2800040 = some (.moveWide .W64 .MOVZ (.gpr 0) 2 0) := rfl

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

end Quic.FrameStream.ARM64
