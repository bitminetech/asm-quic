import Expected.QuicShellCloseARM64Engine

namespace Quic.ShellClose.ARM64
open Arm64

theorem linuxService (s : State) (svc : State → State) :
    execInstWithSvc svc (.system false 0) s = svc s := rfl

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

theorem decode_f9400674 :
    Arm64.decode 0xf9400674 = some (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) := rfl

theorem decode_91004275 :
    Arm64.decode 0x91004275 = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) := rfl

theorem decode_b4000114 :
    Arm64.decode 0xb4000114 = some (.cbz .W64 false (.gpr 20) 32) := rfl

theorem decode_f94002a0 :
    Arm64.decode 0xf94002a0 = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) := rfl

theorem decode_d2800728 :
    Arm64.decode 0xd2800728 = some (.moveWide .W64 .MOVZ (.gpr 8) 57 0) := rfl

theorem decode_d4000001 :
    Arm64.decode 0xd4000001 = some (.system false 0) := rfl

theorem decode_f90006a0 :
    Arm64.decode 0xf90006a0 = some (.str .X64 (.gpr 0) (.Offset (.gpr 21) 8)) := rfl

theorem decode_9100a2b5 :
    Arm64.decode 0x9100a2b5 = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) := rfl

theorem decode_d1000694 :
    Arm64.decode 0xd1000694 = some (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) := rfl

theorem decode_b5ffff54 :
    Arm64.decode 0xb5ffff54 = some (.cbz .W64 true (.gpr 20) (-24)) := rfl

theorem decode_f900067f :
    Arm64.decode 0xf900067f = some (.str .X64 .xzr (.Offset (.gpr 19) 8)) := rfl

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

theorem decode_a8c67bfd :
    Arm64.decode 0xa8c67bfd = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

theorem decode_b40000f4 :
    Arm64.decode 0xb40000f4 = some (.cbz .W64 false (.gpr 20) 28) := rfl

theorem decode_94001fd9 :
    Arm64.decode 0x94001fd9 = some (.bl 32612) := rfl

theorem decode_b9000aa0 :
    Arm64.decode 0xb9000aa0 = some (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) := rfl

theorem decode_b5ffff74 :
    Arm64.decode 0xb5ffff74 = some (.cbz .W64 true (.gpr 20) (-20)) := rfl

theorem decode_90000070 :
    Arm64.decode 0x90000070 = some (.adr true (.gpr 16) 49152) := rfl

theorem decode_f9402e10 :
    Arm64.decode 0xf9402e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) := rfl

theorem decode_d61f0200 :
    Arm64.decode 0xd61f0200 = some (.br (.gpr 16)) := rfl

theorem decode_b4000134 :
    Arm64.decode 0xb4000134 = some (.cbz .W64 false (.gpr 20) 36) := rfl

theorem decode_9400027f :
    Arm64.decode 0x9400027f = some (.bl 2556) := rfl

theorem decode_94000280 :
    Arm64.decode 0x94000280 = some (.bl 2560) := rfl

theorem decode_b9000ea0 :
    Arm64.decode 0xb9000ea0 = some (.str .W32 (.gpr 0) (.Offset (.gpr 21) 12)) := rfl

theorem decode_b5ffff34 :
    Arm64.decode 0xb5ffff34 = some (.cbz .W64 true (.gpr 20) (-28)) := rfl

theorem decode_b0000010 :
    Arm64.decode 0xb0000010 = some (.adr true (.gpr 16) 4096) := rfl

theorem decode_f9460e10 :
    Arm64.decode 0xf9460e10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) := rfl

theorem decode_f945fa10 :
    Arm64.decode 0xf945fa10 = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) := rfl

end Quic.ShellClose.ARM64
