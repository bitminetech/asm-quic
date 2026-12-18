import Expected.QuicOnMaxStreamDataARM64Program
namespace Quic.OnMaxStreamData.ARM64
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

theorem decode_a9046bf9 :
    Arm64.decode 0xa9046bf9 = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := rfl

theorem decode_a90573fb :
    Arm64.decode 0xa90573fb = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := rfl

theorem decode_aa0003f3 :
    Arm64.decode 0xaa0003f3 = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0203f4 :
    Arm64.decode 0xaa0203f4 = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_f9400835 :
    Arm64.decode 0xf9400835 = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 1) 16)) := rfl

theorem decode_97fffe8e :
    Arm64.decode 0x97fffe8e = some (.bl (-1480)) := rfl

theorem decode_f9400689 :
    Arm64.decode 0xf9400689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := rfl

theorem decode_b40000c9 :
    Arm64.decode 0xb40000c9 = some (.cbz .W64 false (.gpr 9) 24) := rfl

theorem decode_8b09026a :
    Arm64.decode 0x8b09026a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_f9403d49 :
    Arm64.decode 0xf9403d49 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 120)) := rfl

theorem decode_eb0902bf :
    Arm64.decode 0xeb0902bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) := rfl

theorem decode_9a8982a9 :
    Arm64.decode 0x9a8982a9 = some (.condSelect .W64 .CSEL (.gpr 9) (.gpr 21) (.gpr 9) .HI) := rfl

theorem decode_f9003d49 :
    Arm64.decode 0xf9003d49 = some (.str .X64 (.gpr 9) (.Offset (.gpr 10) 120)) := rfl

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

theorem decode_a8c67bfd :
    Arm64.decode 0xa8c67bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.OnMaxStreamData.ARM64
