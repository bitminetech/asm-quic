import Expected.QuicOnOpenStreamARM64Program
namespace Quic.OnOpenStream.ARM64
open Arm64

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

theorem decode_aa0003f7 :
    Arm64.decode 0xaa0003f7 = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0103f4 :
    Arm64.decode 0xaa0103f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_aa0203f5 :
    Arm64.decode 0xaa0203f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_91004001 :
    Arm64.decode 0x91004001 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 16 false) := rfl

theorem decode_aa1403e0 :
    Arm64.decode 0xaa1403e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_910103e2 :
    Arm64.decode 0x910103e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) := rfl

theorem decode_97ffd34d :
    Arm64.decode 0x97ffd34d = some (.bl (-45772)) := rfl

theorem decode_f94023e0 :
    Arm64.decode 0xf94023e0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64)) := rfl

theorem decode_b4000220 :
    Arm64.decode 0xb4000220 = some (.cbz .W64 false (.gpr 0) 68) := rfl

theorem decode_8b000293 :
    Arm64.decode 0x8b000293 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 20) (.gpr 0) .LSL 0) := rfl

theorem decode_f9400669 :
    Arm64.decode 0xf9400669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) := rfl

theorem decode_f100093f :
    Arm64.decode 0xf100093f = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) := rfl

theorem decode_540001a1 :
    Arm64.decode 0x540001a1 = some (.bCond .NE 52) := rfl

theorem decode_92800009 :
    Arm64.decode 0x92800009 = some (.moveWide .W64 .MOVN (.gpr 9) 0 0) := rfl

theorem decode_f9400eea :
    Arm64.decode 0xf9400eea = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 24)) := rfl

theorem decode_f90027e9 :
    Arm64.decode 0xf90027e9 = some (.str .X64 (.gpr 9) (.Offset .sp 72)) := rfl

theorem decode_f9002bea :
    Arm64.decode 0xf9002bea = some (.str .X64 (.gpr 10) (.Offset .sp 80)) := rfl

theorem decode_910103e1 :
    Arm64.decode 0x910103e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) := rfl

theorem decode_97ffff28 :
    Arm64.decode 0x97ffff28 = some (.bl (-864)) := rfl

theorem decode_b50000a0 :
    Arm64.decode 0xb50000a0 = some (.cbz .W64 true (.gpr 0) 20) := rfl

theorem decode_97ffffc4 :
    Arm64.decode 0x97ffffc4 = some (.bl (-240)) := rfl

theorem decode_1400000f :
    Arm64.decode 0x1400000f = some (.b 60) := rfl

theorem decode_d28000c0 :
    Arm64.decode 0xd28000c0 = some (.moveWide .W64 .MOVZ (.gpr 0) 6 0) := rfl

theorem decode_9101c3e1 :
    Arm64.decode 0x9101c3e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false) := rfl

theorem decode_d2800509 :
    Arm64.decode 0xd2800509 = some (.moveWide .W64 .MOVZ (.gpr 9) 40 0) := rfl

theorem decode_a9002420 :
    Arm64.decode 0xa9002420 = some (.stp .W64 (.gpr 0) (.gpr 9) (.Offset (.gpr 1) 0)) := rfl

theorem decode_aa1503e0 :
    Arm64.decode 0xaa1503e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) := rfl

theorem decode_910203e2 :
    Arm64.decode 0x910203e2 = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := rfl

theorem decode_97ffd2f0 :
    Arm64.decode 0x97ffd2f0 = some (.bl (-46144)) := rfl

theorem decode_b50000e0 :
    Arm64.decode 0xb50000e0 = some (.cbz .W64 true (.gpr 0) 28) := rfl

theorem decode_f94043e9 :
    Arm64.decode 0xf94043e9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 128)) := rfl

theorem decode_8b0902a9 :
    Arm64.decode 0x8b0902a9 = some (.addSubShift .W64 .ADD (.gpr 9) (.gpr 21) (.gpr 9) .LSL 0) := rfl

theorem decode_f9400aea :
    Arm64.decode 0xf9400aea = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 16)) := rfl

theorem decode_f9000d2a :
    Arm64.decode 0xf9000d2a = some (.str .X64 (.gpr 10) (.Offset (.gpr 9) 24)) := rfl

theorem decode_f900112a :
    Arm64.decode 0xf900112a = some (.str .X64 (.gpr 10) (.Offset (.gpr 9) 32)) := rfl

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

end Quic.OnOpenStream.ARM64
