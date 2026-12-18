import Expected.QuicOnResetStreamARM64Program
namespace Quic.OnResetStream.ARM64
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

theorem decode_aa0103f5 :
    Arm64.decode 0xaa0103f5 = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 1) .LSL 0) := rfl

theorem decode_97fffee6 :
    Arm64.decode 0x97fffee6 = some (.bl (-1128)) := rfl

theorem decode_f9400689 :
    Arm64.decode 0xf9400689 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := rfl

theorem decode_b40003c9 :
    Arm64.decode 0xb40003c9 = some (.cbz .W64 false (.gpr 9) 120) := rfl

theorem decode_8b090276 :
    Arm64.decode 0x8b090276 = some (.addSubShift .W64 .ADD (.gpr 22) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_f9401ac9 :
    Arm64.decode 0xf9401ac9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 48)) := rfl

theorem decode_f278013f :
    Arm64.decode 0xf278013f = some (.logicalImm .W64 .ANDS .xzr (.gpr 9) 256) := rfl

theorem decode_54000341 :
    Arm64.decode 0x54000341 = some (.bCond .NE 104) := rfl

theorem decode_f94002a9 :
    Arm64.decode 0xf94002a9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0)) := rfl

theorem decode_8b090277 :
    Arm64.decode 0x8b090277 = some (.addSubShift .W64 .ADD (.gpr 23) (.gpr 19) (.gpr 9) .LSL 0) := rfl

theorem decode_aa1603e0 :
    Arm64.decode 0xaa1603e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) := rfl

theorem decode_aa1703e1 :
    Arm64.decode 0xaa1703e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 23) .LSL 0) := rfl

theorem decode_910062a2 :
    Arm64.decode 0x910062a2 = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 24 false) := rfl

theorem decode_aa1403e3 :
    Arm64.decode 0xaa1403e3 = some (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 20) .LSL 0) := rfl

theorem decode_97ffff25 :
    Arm64.decode 0x97ffff25 = some (.bl (-876)) := rfl

theorem decode_f9400289 :
    Arm64.decode 0xf9400289 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := rfl

theorem decode_b5000229 :
    Arm64.decode 0xb5000229 = some (.cbz .W64 true (.gpr 9) 68) := rfl

theorem decode_a9412aa9 :
    Arm64.decode 0xa9412aa9 = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 16)) := rfl

theorem decode_f9001ec9 :
    Arm64.decode 0xf9001ec9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 56)) := rfl

theorem decode_f9409ec9 :
    Arm64.decode 0xf9409ec9 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 312)) := rfl

theorem decode_cb090149 :
    Arm64.decode 0xcb090149 = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 10) (.gpr 9) .LSL 0) := rfl

theorem decode_f94432eb :
    Arm64.decode 0xf94432eb = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 23) 2144)) := rfl

theorem decode_8b09016b :
    Arm64.decode 0x8b09016b = some (.addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 9) .LSL 0) := rfl

theorem decode_f90432eb :
    Arm64.decode 0xf90432eb = some (.str .X64 (.gpr 11) (.Offset (.gpr 23) 2144)) := rfl

theorem decode_f9009eca :
    Arm64.decode 0xf9009eca = some (.str .X64 (.gpr 10) (.Offset (.gpr 22) 312)) := rfl

theorem decode_d280210a :
    Arm64.decode 0xd280210a = some (.moveWide .W64 .MOVZ (.gpr 10) 264 0) := rfl

theorem decode_aa0a0129 :
    Arm64.decode 0xaa0a0129 = some (.logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := rfl

theorem decode_927df929 :
    Arm64.decode 0x927df929 = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-5)) := rfl

theorem decode_f9001ac9 :
    Arm64.decode 0xf9001ac9 = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 48)) := rfl

theorem decode_aa1303e0 :
    Arm64.decode 0xaa1303e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := rfl

theorem decode_91002281 :
    Arm64.decode 0x91002281 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 8 false) := rfl

theorem decode_97fffd97 :
    Arm64.decode 0x97fffd97 = some (.bl (-2468)) := rfl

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

end Quic.OnResetStream.ARM64
