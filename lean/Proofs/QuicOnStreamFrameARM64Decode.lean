import Expected.QuicOnStreamFrameARM64Program
namespace Quic.OnStreamFrame.ARM64
open Arm64

theorem decode_a9b87bfd :
    Arm64.decode 0xa9b87bfd = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))) := rfl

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

theorem decode_aa0303f6 :
    Arm64.decode 0xaa0303f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) := rfl

theorem decode_a9412697 :
    Arm64.decode 0xa9412697 = some (.ldp .W64 false (.gpr 23) (.gpr 9) (.Offset (.gpr 20) 16)) := rfl

theorem decode_ab0902f8 :
    Arm64.decode 0xab0902f8 = some (.addSubShift .W64 .ADDS (.gpr 24) (.gpr 23) (.gpr 9) .LSL 0) := rfl

theorem decode_540004a2 :
    Arm64.decode 0x540004a2 = some (.bCond .CS 148) := rfl

theorem decode_d37eff09 :
    Arm64.decode 0xd37eff09 = some (.bitfield .W64 .UBFM (.gpr 9) (.gpr 24) 62 63) := rfl

theorem decode_b5000469 :
    Arm64.decode 0xb5000469 = some (.cbz .W64 true (.gpr 9) 140) := rfl

theorem decode_aa1603e2 :
    Arm64.decode 0xaa1603e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_97ffff7b :
    Arm64.decode 0x97ffff7b = some (.bl (-532)) := rfl

theorem decode_f94006d9 :
    Arm64.decode 0xf94006d9 = some (.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 22) 8)) := rfl

theorem decode_b4000439 :
    Arm64.decode 0xb4000439 = some (.cbz .W64 false (.gpr 25) 132) := rfl

theorem decode_8b19027a :
    Arm64.decode 0x8b19027a = some (.addSubShift .W64 .ADD (.gpr 26) (.gpr 19) (.gpr 25) .LSL 0) := rfl

theorem decode_f9401b49 :
    Arm64.decode 0xf9401b49 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 48)) := rfl

theorem decode_f278013f :
    Arm64.decode 0xf278013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 256) := rfl

theorem decode_540003a1 :
    Arm64.decode 0x540003a1 = some (.bCond .NE 116) := rfl

theorem decode_f9401689 :
    Arm64.decode 0xf9401689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 40)) := rfl

theorem decode_a90627f8 :
    Arm64.decode 0xa90627f8 = some (.stp .W64 (.gpr 24) (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_aa1a03e0 :
    Arm64.decode 0xaa1a03e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 26) .LSL 0) := rfl

theorem decode_f9400289 :
    Arm64.decode 0xf9400289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := rfl

theorem decode_8b090261 :
    Arm64.decode 0x8b090261 = some (.addSubShift .W64 .ADD (.gpr 1) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_910183e2 :
    Arm64.decode 0x910183e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := rfl

theorem decode_aa1603e3 :
    Arm64.decode 0xaa1603e3 = some (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_97ffffb9 :
    Arm64.decode 0x97ffffb9 = some (.bl (-284)) := rfl

theorem decode_f94002c9 :
    Arm64.decode 0xf94002c9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) := rfl

theorem decode_b5000269 :
    Arm64.decode 0xb5000269 = some (.cbz .W64 true (.gpr 9) 76) := rfl

theorem decode_f9409f49 :
    Arm64.decode 0xf9409f49 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 312)) := rfl

theorem decode_eb0902ff :
    Arm64.decode 0xeb0902ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 9) .LSL 0) := rfl

theorem decode_9a8922e9 :
    Arm64.decode 0x9a8922e9 = some (.condSelect .W64 .CSEL (.gpr 9) (.gpr 23) (.gpr 9) .CS) := rfl

theorem decode_eb18013f :
    Arm64.decode 0xeb18013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 24) .LSL 0) := rfl

theorem decode_540001c2 :
    Arm64.decode 0x540001c2 = some (.bCond .CS 56) := rfl

theorem decode_cb17012a :
    Arm64.decode 0xcb17012a = some (.addSubShift .W64 .SUB (.gpr 10) (.gpr 9) (.gpr 23) .LSL 0) := rfl

theorem decode_f940128b :
    Arm64.decode 0xf940128b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 32)) := rfl

theorem decode_8b0a016a :
    Arm64.decode 0x8b0a016a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 11) (.gpr 10) .LSL 0) := rfl

theorem decode_a90627f9 :
    Arm64.decode 0xa90627f9 = some (.stp .W64 (.gpr 25) (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_a9072bf8 :
    Arm64.decode 0xa9072bf8 = some (.stp .W64 (.gpr 24) (.gpr 10) (.Offset .sp 112)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_aa1503e2 :
    Arm64.decode 0xaa1503e2 = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_9400000c :
    Arm64.decode 0x9400000c = some (.bl 48) := rfl

theorem decode_14000003 :
    Arm64.decode 0x14000003 = some (.b 12) := rfl

theorem decode_d2800069 :
    Arm64.decode 0xd2800069 = some (.moveWide .W64 .MOVZ (.gpr 9) 3 0) := rfl

theorem decode_a9007ec9 :
    Arm64.decode 0xa9007ec9 = some (.stp .W64 (.gpr 9) .xzr (.Offset (.gpr 22) 0)) := rfl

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

theorem decode_a8c87bfd :
    Arm64.decode 0xa8c87bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.OnStreamFrame.ARM64
