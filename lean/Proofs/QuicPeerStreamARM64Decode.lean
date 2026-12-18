import Expected.QuicPeerStreamARM64Program
namespace Quic.PeerStream.ARM64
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

theorem decode_aa0003f8 :
    Arm64.decode 0xaa0003f8 = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0) := rfl

theorem decode_aa0203f7 :
    Arm64.decode 0xaa0203f7 = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0) := rfl

theorem decode_a9405029 :
    Arm64.decode 0xa9405029 = some (.ldp .W64 false (.gpr 9) (.gpr 20) (.Offset (.gpr 1) 0)) := rfl

theorem decode_8b090313 :
    Arm64.decode 0x8b090313 = some (.addSubShift .W64 .ADD (.gpr 19) (.gpr 24) (.gpr 9) .LSL 0) := rfl

theorem decode_f90033e9 :
    Arm64.decode 0xf90033e9 = some (.str .X64 (.gpr 9) (.Offset .sp 96)) := rfl

theorem decode_d280000a :
    Arm64.decode 0xd280000a = some (.moveWide .W64 .MOVZ (.gpr 10) 0 0) := rfl

theorem decode_37080274 :
    Arm64.decode 0x37080274 = some (.tbz .W32 true (.gpr 20) 1 76) := rfl

theorem decode_91002022 :
    Arm64.decode 0x91002022 = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 1) 8 false) := rfl

theorem decode_91222261 :
    Arm64.decode 0x91222261 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 2184 false) := rfl

theorem decode_9101a3e3 :
    Arm64.decode 0x9101a3e3 = some (.addSubImm .W64 .ADD (.gpr 3) .sp 104 false) := rfl

theorem decode_97fffd9b :
    Arm64.decode 0x97fffd9b = some (.bl (-2452)) := rfl

theorem decode_f94037ea :
    Arm64.decode 0xf94037ea = some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 104)) := rfl

theorem decode_b100055f :
    Arm64.decode 0xb100055f = some (.addSubImm .W64 .ADDS .xzr (.gpr 10) 1 false) := rfl

theorem decode_540004c1 :
    Arm64.decode 0x540004c1 = some (.bCond .NE 152) := rfl

theorem decode_92400289 :
    Arm64.decode 0x92400289 = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 20) 1) := rfl

theorem decode_f9400a6b :
    Arm64.decode 0xf9400a6b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 16)) := rfl

theorem decode_d342fe95 :
    Arm64.decode 0xd342fe95 = some (.bitfield .W64 .UBFM (.gpr 21) (.gpr 20) 2 63) := rfl

theorem decode_eb0b013f :
    Arm64.decode 0xeb0b013f = some (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 11) .LSL 0) := rfl

theorem decode_54000101 :
    Arm64.decode 0x54000101 = some (.bCond .NE 32) := rfl

theorem decode_f9443669 :
    Arm64.decode 0xf9443669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2152)) := rfl

theorem decode_eb0902bf :
    Arm64.decode 0xeb0902bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) := rfl

theorem decode_540003a3 :
    Arm64.decode 0x540003a3 = some (.bCond .CC 116) := rfl

theorem decode_d28000a0 :
    Arm64.decode 0xd28000a0 = some (.moveWide .W64 .MOVZ (.gpr 0) 5 0) := rfl

theorem decode_1400001b :
    Arm64.decode 0x1400001b = some (.b 108) := rfl

theorem decode_d2800080 :
    Arm64.decode 0xd2800080 = some (.moveWide .W64 .MOVZ (.gpr 0) 4 0) := rfl

theorem decode_14000019 :
    Arm64.decode 0x14000019 = some (.b 100) := rfl

theorem decode_f9443e6b :
    Arm64.decode 0xf9443e6b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 2168)) := rfl

theorem decode_eb0b02bf :
    Arm64.decode 0xeb0b02bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 11) .LSL 0) := rfl

theorem decode_54ffff82 :
    Arm64.decode 0x54ffff82 = some (.bCond .CS (-16)) := rfl

theorem decode_f9443a76 :
    Arm64.decode 0xf9443a76 = some (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 2160)) := rfl

theorem decode_eb1602bf :
    Arm64.decode 0xeb1602bf = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0) := rfl

theorem decode_54000263 :
    Arm64.decode 0x54000263 = some (.bCond .CC 76) := rfl

theorem decode_92400294 :
    Arm64.decode 0x92400294 = some (.logicalImm .W64 .AND (.gpr 20) (.gpr 20) 1) := rfl

theorem decode_aa160a89 :
    Arm64.decode 0xaa160a89 = some (.logicalShift .W64 .ORR (.gpr 9) (.gpr 20) (.gpr 22) .LSL 2) := rfl

theorem decode_a906ffe9 :
    Arm64.decode 0xa906ffe9 = some (.stp .W64 (.gpr 9) .xzr (.Offset .sp 104)) := rfl

theorem decode_aa1803e0 :
    Arm64.decode 0xaa1803e0 = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) := rfl

theorem decode_910183e1 :
    Arm64.decode 0x910183e1 = some (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) := rfl

theorem decode_97fffcef :
    Arm64.decode 0x97fffcef = some (.bl (-3140)) := rfl

theorem decode_b5000140 :
    Arm64.decode 0xb5000140 = some (.cbz .W64 true (.gpr 0) 40) := rfl

theorem decode_910006d6 :
    Arm64.decode 0x910006d6 = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) := rfl

theorem decode_f9043a76 :
    Arm64.decode 0xf9043a76 = some (.str .X64 (.gpr 22) (.Offset (.gpr 19) 2160)) := rfl

theorem decode_eb1502df :
    Arm64.decode 0xeb1502df = some (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) := rfl

theorem decode_54fffee9 :
    Arm64.decode 0x54fffee9 = some (.bCond .LS (-36)) := rfl

theorem decode_f9444669 :
    Arm64.decode 0xf9444669 = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2184)) := rfl

theorem decode_d2802c0a :
    Arm64.decode 0xd2802c0a = some (.moveWide .W64 .MOVZ (.gpr 10) 352 0) := rfl

theorem decode_f941d30b :
    Arm64.decode 0xf941d30b = some (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 24) 928)) := rfl

theorem decode_9b0a2d2a :
    Arm64.decode 0x9b0a2d2a = some (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 10) (.gpr 11)) := rfl

theorem decode_14000003 :
    Arm64.decode 0x14000003 = some (.b 12) := rfl

theorem decode_d2800020 :
    Arm64.decode 0xd2800020 = some (.moveWide .W64 .MOVZ (.gpr 0) 1 0) := rfl

theorem decode_a9002ae0 :
    Arm64.decode 0xa9002ae0 = some (.stp .W64 (.gpr 0) (.gpr 10) (.Offset (.gpr 23) 0)) := rfl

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

end Quic.PeerStream.ARM64
