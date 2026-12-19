import Expected.QuicAckFrameARM64Program
namespace Quic.AckFrame.ARM64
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

theorem decode_d100c3ff :
    Arm64.decode 0xd100c3ff = some (.addSubImm .W64 .SUB .sp .sp 48 false) := rfl

theorem decode_aa0203f3 :
    Arm64.decode 0xaa0203f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_aa0103f4 :
    Arm64.decode 0xaa0103f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_91014015 :
    Arm64.decode 0x91014015 = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 0) 80 false) := rfl

theorem decode_aa0303f6 :
    Arm64.decode 0xaa0303f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) := rfl

theorem decode_f9400029 :
    Arm64.decode 0xf9400029 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0)) := rfl

theorem decode_d280940a :
    Arm64.decode 0xd280940a = some (.moveWide .W64 .MOVZ (.gpr 10) 1184 0) := rfl

theorem decode_cb09014a :
    Arm64.decode 0xcb09014a = some (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_f100a15f :
    Arm64.decode 0xf100a15f = some (.addSubImm .W64 .SUBS .xzr (.gpr 10) 40 false) := rfl

theorem decode_54001223 :
    Arm64.decode 0x54001223 = some (.bCond .CC 580) := rfl

theorem decode_f9402417 :
    Arm64.decode 0xf9402417 = some (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 0) 72)) := rfl

theorem decode_d10006f7 :
    Arm64.decode 0xd10006f7 = some (.addSubImm .W64 .SUB (.gpr 23) (.gpr 23) 1 false) := rfl

theorem decode_d100814a :
    Arm64.decode 0xd100814a = some (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 32 false) := rfl

theorem decode_d344fd4a :
    Arm64.decode 0xd344fd4a = some (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 4 63) := rfl

theorem decode_eb0a02ff :
    Arm64.decode 0xeb0a02ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0) := rfl

theorem decode_9a8a92f7 :
    Arm64.decode 0x9a8a92f7 = some (.condSelect .W64 .CSEL (.gpr 23) (.gpr 23) (.gpr 10) .LS) := rfl

theorem decode_8b090260 :
    Arm64.decode 0x8b090260 = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_5280004a :
    Arm64.decode 0x5280004a = some (.moveWide .W32 .MOVZ (.gpr 10) 2 0) := rfl

theorem decode_3800140a :
    Arm64.decode 0x3800140a = some (.str .B8 (.gpr 10) (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_f94006a1 :
    Arm64.decode 0xf94006a1 = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 21) 8)) := rfl

theorem decode_f90003e1 :
    Arm64.decode 0xf90003e1 = some (.str .X64 (.gpr 1) (.Offset .sp 0)) := rfl

theorem decode_d2800102 :
    Arm64.decode 0xd2800102 = some (.moveWide .W64 .MOVZ (.gpr 2) 8 0) := rfl

theorem decode_f90007e2 :
    Arm64.decode 0xf90007e2 = some (.str .X64 (.gpr 2) (.Offset .sp 8)) := rfl

theorem decode_f90013e0 :
    Arm64.decode 0xf90013e0 = some (.str .X64 (.gpr 0) (.Offset .sp 32)) := rfl

theorem decode_910003e0 :
    Arm64.decode 0x910003e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := rfl

theorem decode_910023e1 :
    Arm64.decode 0x910023e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false) := rfl

theorem decode_910043e2 :
    Arm64.decode 0x910043e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) := rfl

theorem decode_97ffc0f0 :
    Arm64.decode 0x97ffc0f0 = some (.bl (-64576)) := rfl

theorem decode_b4000040 :
    Arm64.decode 0xb4000040 = some (.cbz .W64 false (.gpr 0) 8) := rfl

theorem decode_d4200000 :
    Arm64.decode 0xd4200000 = some (.system true 0) := rfl

theorem decode_f94013e0 :
    Arm64.decode 0xf94013e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)) := rfl

theorem decode_910063e1 :
    Arm64.decode 0x910063e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false) := rfl

theorem decode_f9400be2 :
    Arm64.decode 0xf9400be2 = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)) := rfl

theorem decode_8b020003 :
    Arm64.decode 0x8b020003 = some (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0) := rfl

theorem decode_38401424 :
    Arm64.decode 0x38401424 = some (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)) := rfl

theorem decode_38001404 :
    Arm64.decode 0x38001404 = some (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)) := rfl

theorem decode_eb03001f :
    Arm64.decode 0xeb03001f = some (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0) := rfl

theorem decode_54ffffa1 :
    Arm64.decode 0x54ffffa1 = some (.bCond .NE (-12)) := rfl

theorem decode_d2800001 :
    Arm64.decode 0xd2800001 = some (.moveWide .W64 .MOVZ (.gpr 1) 0 0) := rfl

theorem decode_f9400a89 :
    Arm64.decode 0xf9400a89 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 16)) := rfl

theorem decode_f100093f :
    Arm64.decode 0xf100093f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) := rfl

theorem decode_54000121 :
    Arm64.decode 0x54000121 = some (.bCond .NE 36) := rfl

theorem decode_f9400689 :
    Arm64.decode 0xf9400689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := rfl

theorem decode_f85d02aa :
    Arm64.decode 0xf85d02aa = some (.ldr .W64 .X64 false (.gpr 10) (.UnscaledOffset (.gpr 21) (-48))) := rfl

theorem decode_eb0a0121 :
    Arm64.decode 0xeb0a0121 = some (.addSubShift .W64 .SUBS (.gpr 1) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_9a8133e1 :
    Arm64.decode 0x9a8133e1 = some (.condSelect .W64 .CSEL (.gpr 1) .xzr (.gpr 1) .CC) := rfl

theorem decode_d343fc21 :
    Arm64.decode 0xd343fc21 = some (.bitfield .W64 .UBFM (.gpr 1) (.gpr 1) 3 63) := rfl

theorem decode_b24077e9 :
    Arm64.decode 0xb24077e9 = some (.logicalImm .W64 .ORR (.gpr 9) .xzr 1073741823) := rfl

theorem decode_eb09003f :
    Arm64.decode 0xeb09003f = some (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0) := rfl

theorem decode_9a899021 :
    Arm64.decode 0x9a899021 = some (.condSelect .W64 .CSEL (.gpr 1) (.gpr 1) (.gpr 9) .LS) := rfl

theorem decode_97ffc0d2 :
    Arm64.decode 0x97ffc0d2 = some (.bl (-64696)) := rfl

theorem decode_aa1703e1 :
    Arm64.decode 0xaa1703e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 23) .LSL 0) := rfl

theorem decode_97ffc0bf :
    Arm64.decode 0x97ffc0bf = some (.bl (-64772)) := rfl

theorem decode_a9402aa9 :
    Arm64.decode 0xa9402aa9 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 0)) := rfl

theorem decode_cb090141 :
    Arm64.decode 0xcb090141 = some (.addSubShift .W64 .SUB (.gpr 1) (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_97ffc0ab :
    Arm64.decode 0x97ffc0ab = some (.bl (-64852)) := rfl

theorem decode_b40005b7 :
    Arm64.decode 0xb40005b7 = some (.cbz .W64 false (.gpr 23) 180) := rfl

theorem decode_f84106a9 :
    Arm64.decode 0xf84106a9 = some (.ldr .W64 .X64 false (.gpr 9) (.PostIndex (.gpr 21) 16)) := rfl

theorem decode_a9402eaa :
    Arm64.decode 0xa9402eaa = some (.ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 21) 0)) := rfl

theorem decode_cb0b0121 :
    Arm64.decode 0xcb0b0121 = some (.addSubShift .W64 .SUB (.gpr 1) (.gpr 9) (.gpr 11) .LSL 0) := rfl

theorem decode_d1000821 :
    Arm64.decode 0xd1000821 = some (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 2 false) := rfl

theorem decode_cb0a0178 :
    Arm64.decode 0xcb0a0178 = some (.addSubShift .W64 .SUB (.gpr 24) (.gpr 11) (.gpr 10) .LSL 0) := rfl

theorem decode_97ffc093 :
    Arm64.decode 0x97ffc093 = some (.bl (-64948)) := rfl

theorem decode_aa1803e1 :
    Arm64.decode 0xaa1803e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 24) .LSL 0) := rfl

theorem decode_97ffc080 :
    Arm64.decode 0x97ffc080 = some (.bl (-65024)) := rfl

theorem decode_17ffffd4 :
    Arm64.decode 0x17ffffd4 = some (.b (-176)) := rfl

theorem decode_cb130000 :
    Arm64.decode 0xcb130000 = some (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 19) .LSL 0) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_f90002c0 :
    Arm64.decode 0xf90002c0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 22) 0)) := rfl

theorem decode_9100c3ff :
    Arm64.decode 0x9100c3ff = some (.addSubImm .W64 .ADD .sp .sp 48 false) := rfl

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

end Quic.AckFrame.ARM64
