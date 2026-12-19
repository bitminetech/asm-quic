import Expected.QuicFrameNewCidARM64Program
namespace Quic.FrameNewCid.ARM64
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

theorem decode_f9400821 :
    Arm64.decode 0xf9400821 = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 16)) := rfl

theorem decode_f90023e8 :
    Arm64.decode 0xf90023e8 = some (.str .X64 (.gpr 8) (.Offset .sp 64)) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_910123e2 :
    Arm64.decode 0x910123e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) := rfl

theorem decode_d280020a :
    Arm64.decode 0xd280020a = some (.moveWide .W64 .MOVZ (.gpr 10) 16 0) := rfl

theorem decode_eb01013f :
    Arm64.decode 0xeb01013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0) := rfl

theorem decode_540010c2 :
    Arm64.decode 0x540010c2 = some (.bCond .CS 536) := rfl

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

theorem decode_54000fe3 :
    Arm64.decode 0x54000fe3 = some (.bCond .CC 508) := rfl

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

theorem decode_f100115f :
    Arm64.decode 0xf100115f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 4 false) := rfl

theorem decode_54fffd41 :
    Arm64.decode 0x54fffd41 = some (.bCond .NE (-88)) := rfl

theorem decode_f94027f6 :
    Arm64.decode 0xf94027f6 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset .sp 72)) := rfl

theorem decode_f94023e8 :
    Arm64.decode 0xf94023e8 = some (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 64)) := rfl

theorem decode_8b080273 :
    Arm64.decode 0x8b080273 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 8) .LSL 0) := rfl

theorem decode_eb0602df :
    Arm64.decode 0xeb0602df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 6) .LSL 0) := rfl

theorem decode_54000d83 :
    Arm64.decode 0x54000d83 = some (.bCond .CC 432) := rfl

theorem decode_54000d42 :
    Arm64.decode 0x54000d42 = some (.bCond .CS 424) := rfl

theorem decode_38696a83 :
    Arm64.decode 0x38696a83 = some (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)) := rfl

theorem decode_b4000ce3 :
    Arm64.decode 0xb4000ce3 = some (.cbz .W64 false (.gpr 3) 412) := rfl

theorem decode_d2800287 :
    Arm64.decode 0xd2800287 = some (.moveWide .W64 .MOVZ (.gpr 7) 20 0) := rfl

theorem decode_eb0300ff :
    Arm64.decode 0xeb0300ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 3) .LSL 0) := rfl

theorem decode_54000c83 :
    Arm64.decode 0x54000c83 = some (.bCond .CC 400) := rfl

theorem decode_cb090027 :
    Arm64.decode 0xcb090027 = some (.addSubShift .W64 .SUB (.gpr 7) (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_91004061 :
    Arm64.decode 0x91004061 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 3) 16 false) := rfl

theorem decode_eb0100ff :
    Arm64.decode 0xeb0100ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) := rfl

theorem decode_54000c03 :
    Arm64.decode 0x54000c03 = some (.bCond .CC 384) := rfl

theorem decode_8b090021 :
    Arm64.decode 0x8b090021 = some (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_8b090294 :
    Arm64.decode 0x8b090294 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) := rfl

theorem decode_f9403667 :
    Arm64.decode 0xf9403667 = some (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 104)) := rfl

theorem decode_b4000ac7 :
    Arm64.decode 0xb4000ac7 = some (.cbz .W64 false (.gpr 7) 344) := rfl

theorem decode_f9407262 :
    Arm64.decode 0xf9407262 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 224)) := rfl

theorem decode_f9406e67 :
    Arm64.decode 0xf9406e67 = some (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 216)) := rfl

theorem decode_eb0700df :
    Arm64.decode 0xeb0700df = some (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 7) .LSL 0) := rfl

theorem decode_54000042 :
    Arm64.decode 0x54000042 = some (.bCond .CS 8) := rfl

theorem decode_aa0703e6 :
    Arm64.decode 0xaa0703e6 = some (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 7) .LSL 0) := rfl

theorem decode_f9404664 :
    Arm64.decode 0xf9404664 = some (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 19) 136)) := rfl

theorem decode_f9406265 :
    Arm64.decode 0xf9406265 = some (.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 19) 192)) := rfl

theorem decode_540000e2 :
    Arm64.decode 0x540000e2 = some (.bCond .CS 28) := rfl

theorem decode_b100045f :
    Arm64.decode 0xb100045f = some (.addSubImm .W64 .ADDS .xzr (.gpr 2) 1 false) := rfl

theorem decode_54000060 :
    Arm64.decode 0x54000060 = some (.bCond .EQ 12) := rfl

theorem decode_eb16005f :
    Arm64.decode 0xeb16005f = some (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 22) .LSL 0) := rfl

theorem decode_54000961 :
    Arm64.decode 0x54000961 = some (.bCond .NE 300) := rfl

theorem decode_aa1603e2 :
    Arm64.decode 0xaa1603e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_14000044 :
    Arm64.decode 0x14000044 = some (.b 272) := rfl

theorem decode_eb06009f :
    Arm64.decode 0xeb06009f = some (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 6) .LSL 0) := rfl

theorem decode_54000322 :
    Arm64.decode 0x54000322 = some (.bCond .CS 100) := rfl

theorem decode_eb0600bf :
    Arm64.decode 0xeb0600bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) := rfl

theorem decode_540008a3 :
    Arm64.decode 0x540008a3 = some (.bCond .CC 276) := rfl

theorem decode_eb04005f :
    Arm64.decode 0xeb04005f = some (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 4) .LSL 0) := rfl

theorem decode_54000821 :
    Arm64.decode 0x54000821 = some (.bCond .NE 260) := rfl

theorem decode_aa0403e2 :
    Arm64.decode 0xaa0403e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 4) .LSL 0) := rfl

theorem decode_f9402667 :
    Arm64.decode 0xf9402667 = some (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 72)) := rfl

theorem decode_b27000e7 :
    Arm64.decode 0xb27000e7 = some (.logicalImm .W64 .ORR (.gpr 7) (.gpr 7) 65536) := rfl

theorem decode_f9002667 :
    Arm64.decode 0xf9002667 = some (.str .X64 (.gpr 7) (.Offset (.gpr 19) 72)) := rfl

theorem decode_9101a268 :
    Arm64.decode 0x9101a268 = some (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 104 false) := rfl

theorem decode_b10004bf :
    Arm64.decode 0xb10004bf = some (.addSubImm .W64 .ADDS .xzr (.gpr 5) 1 false) := rfl

theorem decode_54000400 :
    Arm64.decode 0x54000400 = some (.bCond .EQ 128) := rfl

theorem decode_a94a2a67 :
    Arm64.decode 0xa94a2a67 = some (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 160)) := rfl

theorem decode_a9002907 :
    Arm64.decode 0xa9002907 = some (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 0)) := rfl

theorem decode_a94b2a67 :
    Arm64.decode 0xa94b2a67 = some (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 176)) := rfl

theorem decode_a9012907 :
    Arm64.decode 0xa9012907 = some (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 16)) := rfl

theorem decode_a94c2a67 :
    Arm64.decode 0xa94c2a67 = some (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 192)) := rfl

theorem decode_a9022907 :
    Arm64.decode 0xa9022907 = some (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 32)) := rfl

theorem decode_f9406a67 :
    Arm64.decode 0xf9406a67 = some (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 208)) := rfl

theorem decode_f9001907 :
    Arm64.decode 0xf9001907 = some (.str .X64 (.gpr 7) (.Offset (.gpr 8) 48)) := rfl

theorem decode_eb0502df :
    Arm64.decode 0xeb0502df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 5) .LSL 0) := rfl

theorem decode_54000160 :
    Arm64.decode 0x54000160 = some (.bCond .EQ 44) := rfl

theorem decode_14000014 :
    Arm64.decode 0x14000014 = some (.b 80) := rfl

theorem decode_54000162 :
    Arm64.decode 0x54000162 = some (.bCond .CS 44) := rfl

theorem decode_eb05005f :
    Arm64.decode 0xeb05005f = some (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 5) .LSL 0) := rfl

theorem decode_54000521 :
    Arm64.decode 0x54000521 = some (.bCond .NE 164) := rfl

theorem decode_aa0503e2 :
    Arm64.decode 0xaa0503e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 5) .LSL 0) := rfl

theorem decode_eb0402df :
    Arm64.decode 0xeb0402df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 4) .LSL 0) := rfl

theorem decode_54000161 :
    Arm64.decode 0x54000161 = some (.bCond .NE 44) := rfl

theorem decode_92800007 :
    Arm64.decode 0x92800007 = some (.moveWide .W64 .MOVN (.gpr 7) 0 0) := rfl

theorem decode_f9006267 :
    Arm64.decode 0xf9006267 = some (.str .X64 (.gpr 7) (.Offset (.gpr 19) 192)) := rfl

theorem decode_1400001e :
    Arm64.decode 0x1400001e = some (.b 120) := rfl

theorem decode_54000380 :
    Arm64.decode 0x54000380 = some (.bCond .EQ 112) := rfl

theorem decode_54000340 :
    Arm64.decode 0x54000340 = some (.bCond .EQ 104) := rfl

theorem decode_54000040 :
    Arm64.decode 0x54000040 = some (.bCond .EQ 8) := rfl

theorem decode_1400001c :
    Arm64.decode 0x1400001c = some (.b 112) := rfl

theorem decode_91028268 :
    Arm64.decode 0x91028268 = some (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 160 false) := rfl

theorem decode_f9000103 :
    Arm64.decode 0xf9000103 = some (.str .X64 (.gpr 3) (.Offset (.gpr 8) 0)) := rfl

theorem decode_f900051f :
    Arm64.decode 0xf900051f = some (.str .X64 .xzr (.Offset (.gpr 8) 8)) := rfl

theorem decode_f900091f :
    Arm64.decode 0xf900091f = some (.str .X64 .xzr (.Offset (.gpr 8) 16)) := rfl

theorem decode_f9000d1f :
    Arm64.decode 0xf9000d1f = some (.str .X64 .xzr (.Offset (.gpr 8) 24)) := rfl

theorem decode_f9001116 :
    Arm64.decode 0xf9001116 = some (.str .X64 (.gpr 22) (.Offset (.gpr 8) 32)) := rfl

theorem decode_91002108 :
    Arm64.decode 0x91002108 = some (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 8 false) := rfl

theorem decode_d2800009 :
    Arm64.decode 0xd2800009 = some (.moveWide .W64 .MOVZ (.gpr 9) 0 0) := rfl

theorem decode_38696a87 :
    Arm64.decode 0x38696a87 = some (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)) := rfl

theorem decode_38296907 :
    Arm64.decode 0x38296907 = some (.str .B8 (.gpr 7) (.RegOffset (.gpr 8) (.gpr 9) .UXTX 0)) := rfl

theorem decode_eb03013f :
    Arm64.decode 0xeb03013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 3) .LSL 0) := rfl

theorem decode_54ffff83 :
    Arm64.decode 0x54ffff83 = some (.bCond .CC (-16)) := rfl

theorem decode_8b030294 :
    Arm64.decode 0x8b030294 = some (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 3) .LSL 0) := rfl

theorem decode_91008108 :
    Arm64.decode 0x91008108 = some (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 32 false) := rfl

theorem decode_d2800203 :
    Arm64.decode 0xd2800203 = some (.moveWide .W64 .MOVZ (.gpr 3) 16 0) := rfl

theorem decode_a90d8a66 :
    Arm64.decode 0xa90d8a66 = some (.stp .W64 (.gpr 6) (.gpr 2) (.Offset (.gpr 19) 216)) := rfl

theorem decode_d2800007 :
    Arm64.decode 0xd2800007 = some (.moveWide .W64 .MOVZ (.gpr 7) 0 0) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_d2800147 :
    Arm64.decode 0xd2800147 = some (.moveWide .W64 .MOVZ (.gpr 7) 10 0) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_d2800127 :
    Arm64.decode 0xd2800127 = some (.moveWide .W64 .MOVZ (.gpr 7) 9 0) := rfl

theorem decode_a90006a7 :
    Arm64.decode 0xa90006a7 = some (.stp .W64 (.gpr 7) (.gpr 1) (.Offset (.gpr 21) 0)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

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

end Quic.FrameNewCid.ARM64
