import Expected.QuicOnLossTimerARM64Program
namespace Quic.OnLossTimer.ARM64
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

theorem decode_aa0003f8 :
    Arm64.decode 0xaa0003f8 = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f9400033 :
    Arm64.decode 0xf9400033 = some (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)) := rfl

theorem decode_8b130313 :
    Arm64.decode 0x8b130313 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 24) (.gpr 19) .LSL 0) := rfl

theorem decode_92800015 :
    Arm64.decode 0x92800015 = some (.moveWide .W64 .MOVN (.gpr 21) 0 0) := rfl

theorem decode_d2800014 :
    Arm64.decode 0xd2800014 = some (.moveWide .W64 .MOVZ (.gpr 20) 0 0) := rfl

theorem decode_aa1403e1 :
    Arm64.decode 0xaa1403e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_f9003be1 :
    Arm64.decode 0xf9003be1 = some (.str .X64 (.gpr 1) (.Offset .sp 112)) := rfl

theorem decode_9101c3e0 :
    Arm64.decode 0x9101c3e0 = some (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false) := rfl

theorem decode_9101e3e1 :
    Arm64.decode 0x9101e3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) := rfl

theorem decode_97fff9f6 :
    Arm64.decode 0x97fff9f6 = some (.bl (-6184)) := rfl

theorem decode_f9403fe0 :
    Arm64.decode 0xf9403fe0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)) := rfl

theorem decode_8b000260 :
    Arm64.decode 0x8b000260 = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0) := rfl

theorem decode_f9401c09 :
    Arm64.decode 0xf9401c09 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 56)) := rfl

theorem decode_eb15013f :
    Arm64.decode 0xeb15013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0) := rfl

theorem decode_54000062 :
    Arm64.decode 0x54000062 = some (.bCond .CS 12) := rfl

theorem decode_aa0903f5 :
    Arm64.decode 0xaa0903f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0) := rfl

theorem decode_aa1403f6 :
    Arm64.decode 0xaa1403f6 = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_91000694 :
    Arm64.decode 0x91000694 = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false) := rfl

theorem decode_f1000e9f :
    Arm64.decode 0xf1000e9f = some (.addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false) := rfl

theorem decode_54fffe43 :
    Arm64.decode 0x54fffe43 = some (.bCond .CC (-56)) := rfl

theorem decode_b10006bf :
    Arm64.decode 0xb10006bf = some (.addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false) := rfl

theorem decode_540001c0 :
    Arm64.decode 0x540001c0 = some (.bCond .EQ 56) := rfl

theorem decode_cb180269 :
    Arm64.decode 0xcb180269 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 24) .LSL 0) := rfl

theorem decode_a9065be9 :
    Arm64.decode 0xa9065be9 = some (.stp .W64 (.gpr 9) (.gpr 22) (.Offset .sp 96)) := rfl

theorem decode_aa1803e0 :
    Arm64.decode 0xaa1803e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_97fffe99 :
    Arm64.decode 0x97fffe99 = some (.bl (-1436)) := rfl

theorem decode_91226260 :
    Arm64.decode 0x91226260 = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2200 false) := rfl

theorem decode_f9444a61 :
    Arm64.decode 0xf9444a61 = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 2192)) := rfl

theorem decode_8b010301 :
    Arm64.decode 0x8b010301 = some (.addSubShift .W64 .ADD (.gpr 1) (.gpr 24) (.gpr 1) .LSL 0) := rfl

theorem decode_97fffc8d :
    Arm64.decode 0x97fffc8d = some (.bl (-3532)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_91034301 :
    Arm64.decode 0x91034301 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 208 false) := rfl

theorem decode_97ffff66 :
    Arm64.decode 0x97ffff66 = some (.bl (-616)) := rfl

theorem decode_14000055 :
    Arm64.decode 0x14000055 = some (.b 340) := rfl

theorem decode_92800016 :
    Arm64.decode 0x92800016 = some (.moveWide .W64 .MOVN (.gpr 22) 0 0) := rfl

theorem decode_97fff9d6 :
    Arm64.decode 0x97fff9d6 = some (.bl (-6312)) := rfl

theorem decode_aa0003f7 :
    Arm64.decode 0xaa0003f7 = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_f940f6e9 :
    Arm64.decode 0xf940f6e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 488)) := rfl

theorem decode_b4000349 :
    Arm64.decode 0xb4000349 = some (.cbz .W64 false (.gpr 9) 104) := rfl

theorem decode_f1000a9f :
    Arm64.decode 0xf1000a9f = some (.addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false) := rfl

theorem decode_54000081 :
    Arm64.decode 0x54000081 = some (.bCond .NE 16) := rfl

theorem decode_f9402669 :
    Arm64.decode 0xf9402669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72)) := rfl

theorem decode_f27d013f :
    Arm64.decode 0xf27d013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 8) := rfl

theorem decode_540002a0 :
    Arm64.decode 0x540002a0 = some (.bCond .EQ 84) := rfl

theorem decode_f90033e1 :
    Arm64.decode 0xf90033e1 = some (.str .X64 (.gpr 1) (.Offset .sp 96)) := rfl

theorem decode_9101a3e2 :
    Arm64.decode 0x9101a3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) := rfl

theorem decode_97fffa2a :
    Arm64.decode 0x97fffa2a = some (.bl (-5976)) := rfl

theorem decode_b5000060 :
    Arm64.decode 0xb5000060 = some (.cbz .W64 true (.gpr 0) 12) := rfl

theorem decode_f94037e0 :
    Arm64.decode 0xf94037e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_92800000 :
    Arm64.decode 0x92800000 = some (.moveWide .W64 .MOVN (.gpr 0) 0 0) := rfl

theorem decode_f94022e9 :
    Arm64.decode 0xf94022e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 64)) := rfl

theorem decode_ab000129 :
    Arm64.decode 0xab000129 = some (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) (.gpr 0) .LSL 0) := rfl

theorem decode_b100053f :
    Arm64.decode 0xb100053f = some (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) := rfl

theorem decode_54000041 :
    Arm64.decode 0x54000041 = some (.bCond .NE 8) := rfl

theorem decode_92800029 :
    Arm64.decode 0x92800029 = some (.moveWide .W64 .MOVN (.gpr 9) 1 0) := rfl

theorem decode_54fffb63 :
    Arm64.decode 0x54fffb63 = some (.bCond .CC (-148)) := rfl

theorem decode_b10006df :
    Arm64.decode 0xb10006df = some (.addSubImm .W64 .ADDS .xzr (.gpr 22) 1 false) := rfl

theorem decode_540001e1 :
    Arm64.decode 0x540001e1 = some (.bCond .NE 60) := rfl

theorem decode_d2800016 :
    Arm64.decode 0xd2800016 = some (.moveWide .W64 .MOVZ (.gpr 22) 0 0) := rfl

theorem decode_d2800021 :
    Arm64.decode 0xd2800021 = some (.moveWide .W64 .MOVZ (.gpr 1) 1 0) := rfl

theorem decode_97fff9ad :
    Arm64.decode 0x97fff9ad = some (.bl (-6476)) := rfl

theorem decode_f9400009 :
    Arm64.decode 0xf9400009 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0)) := rfl

theorem decode_f27f013f :
    Arm64.decode 0xf27f013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 2) := rfl

theorem decode_54000080 :
    Arm64.decode 0x54000080 = some (.bCond .EQ 16) := rfl

theorem decode_f27e013f :
    Arm64.decode 0xf27e013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 4) := rfl

theorem decode_d2800036 :
    Arm64.decode 0xd2800036 = some (.moveWide .W64 .MOVZ (.gpr 22) 1 0) := rfl

theorem decode_aa1603e1 :
    Arm64.decode 0xaa1603e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_97fff9a0 :
    Arm64.decode 0x97fff9a0 = some (.bl (-6528)) := rfl

theorem decode_f94002e9 :
    Arm64.decode 0xf94002e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 0)) := rfl

theorem decode_b27d0129 :
    Arm64.decode 0xb27d0129 = some (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 8) := rfl

theorem decode_f90002e9 :
    Arm64.decode 0xf90002e9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) := rfl

theorem decode_f1000adf :
    Arm64.decode 0xf1000adf = some (.addSubImm .W64 .SUBS .xzr (.gpr 22) 2 false) := rfl

theorem decode_54000120 :
    Arm64.decode 0x54000120 = some (.bCond .EQ 36) := rfl

theorem decode_9101c3e2 :
    Arm64.decode 0x9101c3e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 112 false) := rfl

theorem decode_94000012 :
    Arm64.decode 0x94000012 = some (.bl 72) := rfl

theorem decode_f9403be9 :
    Arm64.decode 0xf9403be9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 112)) := rfl

theorem decode_f900c2e9 :
    Arm64.decode 0xf900c2e9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 23) 384)) := rfl

theorem decode_f9447e69 :
    Arm64.decode 0xf9447e69 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2296)) := rfl

theorem decode_b1000529 :
    Arm64.decode 0xb1000529 = some (.addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false) := rfl

theorem decode_54000042 :
    Arm64.decode 0x54000042 = some (.bCond .CS 8) := rfl

theorem decode_f9047e69 :
    Arm64.decode 0xf9047e69 = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 2296)) := rfl

theorem decode_97ffff11 :
    Arm64.decode 0x97ffff11 = some (.bl (-956)) := rfl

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

end Quic.OnLossTimer.ARM64
