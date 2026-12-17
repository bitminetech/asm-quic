import Expected.QuicConnFreeARM64Engine
namespace Quic.ConnFree.ARM64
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

theorem decode_aa0003fb :
    Arm64.decode 0xaa0003fb = some (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f9400033 :
    Arm64.decode 0xf9400033 = some (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)) := rfl

theorem decode_8b130373 :
    Arm64.decode 0x8b130373 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0) := rfl

theorem decode_f943fa60 :
    Arm64.decode 0xf943fa60 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 2032)) := rfl

theorem decode_f9003be0 :
    Arm64.decode 0xf9003be0 = some (.str .X64 (.gpr 0) (.Offset .sp 112)) := rfl

theorem decode_9101c3e1 :
    Arm64.decode 0x9101c3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false) := rfl

theorem decode_aa1b03e0 :
    Arm64.decode 0xaa1b03e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0) := rfl

theorem decode_97ffda2e :
    Arm64.decode 0x97ffda2e = some (.bl (-38728)) := rfl

theorem decode_f9444a76 :
    Arm64.decode 0xf9444a76 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 2192)) := rfl

theorem decode_b40001f6 :
    Arm64.decode 0xb40001f6 = some (.cbz .W64 false (.gpr 22) 60) := rfl

theorem decode_f9444e69 :
    Arm64.decode 0xf9444e69 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2200)) := rfl

theorem decode_8b16036a :
    Arm64.decode 0x8b16036a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 27) (.gpr 22) .LSL 0) := rfl

theorem decode_8b091d4a :
    Arm64.decode 0x8b091d4a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 7) := rfl

theorem decode_f9400140 :
    Arm64.decode 0xf9400140 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 10) 0)) := rfl

theorem decode_b40000a0 :
    Arm64.decode 0xb40000a0 = some (.cbz .W64 false (.gpr 0) 20) := rfl

theorem decode_97ffda23 :
    Arm64.decode 0x97ffda23 = some (.bl (-38772)) := rfl

theorem decode_aa1603e0 :
    Arm64.decode 0xaa1603e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_97ffda1e :
    Arm64.decode 0x97ffda1e = some (.bl (-38792)) := rfl

theorem decode_f940a660 :
    Arm64.decode 0xf940a660 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 328)) := rfl

theorem decode_97ffda19 :
    Arm64.decode 0x97ffda19 = some (.bl (-38812)) := rfl

theorem decode_91056274 :
    Arm64.decode 0x91056274 = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 19) 344 false) := rfl

theorem decode_d2800075 :
    Arm64.decode 0xd2800075 = some (.moveWide .W64 .MOVZ (.gpr 21) 3 0) := rfl

theorem decode_f940ba80 :
    Arm64.decode 0xf940ba80 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 368)) := rfl

theorem decode_97ffda12 :
    Arm64.decode 0x97ffda12 = some (.bl (-38840)) := rfl

theorem decode_f940c680 :
    Arm64.decode 0xf940c680 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 392)) := rfl

theorem decode_97ffda0d :
    Arm64.decode 0x97ffda0d = some (.bl (-38860)) := rfl

theorem decode_f900ba9f :
    Arm64.decode 0xf900ba9f = some (.str .X64 .xzr (.Offset (.gpr 20) 368)) := rfl

theorem decode_f900c69f :
    Arm64.decode 0xf900c69f = some (.str .X64 .xzr (.Offset (.gpr 20) 392)) := rfl

theorem decode_9107c294 :
    Arm64.decode 0x9107c294 = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 496 false) := rfl

theorem decode_f10006b5 :
    Arm64.decode 0xf10006b5 = some (.addSubImm .W64 .SUBS (.gpr 21) (.gpr 21) 1 false) := rfl

theorem decode_54fffe41 :
    Arm64.decode 0x54fffe41 = some (.bCond .NE (-56)) := rfl

theorem decode_f9444674 :
    Arm64.decode 0xf9444674 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 2184)) := rfl

theorem decode_b100069f :
    Arm64.decode 0xb100069f = some (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) := rfl

theorem decode_540001a0 :
    Arm64.decode 0x540001a0 = some (.bCond .EQ 52) := rfl

theorem decode_f90033f4 :
    Arm64.decode 0xf90033f4 = some (.str .X64 (.gpr 20) (.Offset .sp 96)) := rfl

theorem decode_910e8360 :
    Arm64.decode 0x910e8360 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97ffdb70 :
    Arm64.decode 0x97ffdb70 = some (.bl (-37440)) := rfl

theorem decode_f94037e0 :
    Arm64.decode 0xf94037e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := rfl

theorem decode_8b000360 :
    Arm64.decode 0x8b000360 = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0) := rfl

theorem decode_f9400c14 :
    Arm64.decode 0xf9400c14 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 0) 24)) := rfl

theorem decode_9101a3e1 :
    Arm64.decode 0x9101a3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 104 false) := rfl

theorem decode_94000716 :
    Arm64.decode 0x94000716 = some (.bl 7256) := rfl

theorem decode_17fffff3 :
    Arm64.decode 0x17fffff3 = some (.b (-52)) := rfl

theorem decode_f903fa7f :
    Arm64.decode 0xf903fa7f = some (.str .X64 .xzr (.Offset (.gpr 19) 2032)) := rfl

theorem decode_f9044a7f :
    Arm64.decode 0xf9044a7f = some (.str .X64 .xzr (.Offset (.gpr 19) 2192)) := rfl

theorem decode_f900a67f :
    Arm64.decode 0xf900a67f = some (.str .X64 .xzr (.Offset (.gpr 19) 328)) := rfl

theorem decode_b900067f :
    Arm64.decode 0xb900067f = some (.str .W32 .xzr (.Offset (.gpr 19) 4)) := rfl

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

end Quic.ConnFree.ARM64
