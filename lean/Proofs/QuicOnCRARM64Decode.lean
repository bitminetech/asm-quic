import Expected.QuicOnCRARM64Program
namespace Quic.OnCR.ARM64
open Arm64

theorem decode_f9400423 :
    Arm64.decode 0xf9400423 = some (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 8)) := rfl

theorem decode_f9400021 :
    Arm64.decode 0xf9400021 = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) := rfl

theorem decode_eb03003f :
    Arm64.decode 0xeb03003f = some (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0) := rfl

theorem decode_54000e22 :
    Arm64.decode 0x54000e22 = some (.bCond .CS 452) := rfl

theorem decode_38616807 :
    Arm64.decode 0x38616807 = some (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) := rfl

theorem decode_d2802da8 :
    Arm64.decode 0xd2802da8 = some (.moveWide .W64 .MOVZ (.gpr 8) 365 0) := rfl

theorem decode_f10000ff :
    Arm64.decode 0xf10000ff = some (.addSubImm .W64 .SUBS .xzr (.gpr 7) 0 false) := rfl

theorem decode_54000040 :
    Arm64.decode 0x54000040 = some (.bCond .EQ 8) := rfl

theorem decode_d28025e8 :
    Arm64.decode 0xd28025e8 = some (.moveWide .W64 .MOVZ (.gpr 8) 303 0) := rfl

theorem decode_8b070021 :
    Arm64.decode 0x8b070021 = some (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 7) .LSL 0) := rfl

theorem decode_91000421 :
    Arm64.decode 0x91000421 = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 1 false) := rfl

theorem decode_91000824 :
    Arm64.decode 0x91000824 = some (.addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 2 false) := rfl

theorem decode_eb03009f :
    Arm64.decode 0xeb03009f = some (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0) := rfl

theorem decode_54000ce8 :
    Arm64.decode 0x54000ce8 = some (.bCond .HI 412) := rfl

theorem decode_38616806 :
    Arm64.decode 0x38616806 = some (.ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) := rfl

theorem decode_d378dcc6 :
    Arm64.decode 0xd378dcc6 = some (.bitfield .W64 .UBFM (.gpr 6) (.gpr 6) 56 55) := rfl

theorem decode_9100042b :
    Arm64.decode 0x9100042b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 1 false) := rfl

theorem decode_386b6809 :
    Arm64.decode 0x386b6809 = some (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)) := rfl

theorem decode_8b0900c6 :
    Arm64.decode 0x8b0900c6 = some (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 9) .LSL 0) := rfl

theorem decode_8b0400c6 :
    Arm64.decode 0x8b0400c6 = some (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 4) .LSL 0) := rfl

theorem decode_eb0300df :
    Arm64.decode 0xeb0300df = some (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0) := rfl

theorem decode_54000be8 :
    Arm64.decode 0x54000be8 = some (.bCond .HI 380) := rfl

theorem decode_d2800028 :
    Arm64.decode 0xd2800028 = some (.moveWide .W64 .MOVZ (.gpr 8) 1 0) := rfl

theorem decode_aa0603e3 :
    Arm64.decode 0xaa0603e3 = some (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 6) .LSL 0) := rfl

theorem decode_aa0403e1 :
    Arm64.decode 0xaa0403e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0) := rfl

theorem decode_54000ac0 :
    Arm64.decode 0x54000ac0 = some (.bCond .EQ 344) := rfl

theorem decode_91001026 :
    Arm64.decode 0x91001026 = some (.addSubImm .W64 .ADD (.gpr 6) (.gpr 1) 4 false) := rfl

theorem decode_54000aa8 :
    Arm64.decode 0x54000aa8 = some (.bCond .HI 340) := rfl

theorem decode_38616805 :
    Arm64.decode 0x38616805 = some (.ldr .W32 .B8 false (.gpr 5) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) := rfl

theorem decode_d378dca5 :
    Arm64.decode 0xd378dca5 = some (.bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 56 55) := rfl

theorem decode_8b0900a5 :
    Arm64.decode 0x8b0900a5 = some (.addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0) := rfl

theorem decode_9100082b :
    Arm64.decode 0x9100082b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 2 false) := rfl

theorem decode_386b6807 :
    Arm64.decode 0x386b6807 = some (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)) := rfl

theorem decode_d378dce7 :
    Arm64.decode 0xd378dce7 = some (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55) := rfl

theorem decode_91000c2b :
    Arm64.decode 0x91000c2b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 3 false) := rfl

theorem decode_8b0900e7 :
    Arm64.decode 0x8b0900e7 = some (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0) := rfl

theorem decode_8b0700c6 :
    Arm64.decode 0x8b0700c6 = some (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 7) .LSL 0) := rfl

theorem decode_540008e8 :
    Arm64.decode 0x540008e8 = some (.bCond .HI 284) := rfl

theorem decode_f104bd1f :
    Arm64.decode 0xf104bd1f = some (.addSubImm .W64 .SUBS .xzr (.gpr 8) 303 false) := rfl

theorem decode_54000820 :
    Arm64.decode 0x54000820 = some (.bCond .EQ 260) := rfl

theorem decode_aa0403ea :
    Arm64.decode 0xaa0403ea = some (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 4) .LSL 0) := rfl

theorem decode_eb01015f :
    Arm64.decode 0xeb01015f = some (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 1) .LSL 0) := rfl

theorem decode_54000220 :
    Arm64.decode 0x54000220 = some (.bCond .EQ 68) := rfl

theorem decode_386a6807 :
    Arm64.decode 0x386a6807 = some (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 10) .UXTX 0)) := rfl

theorem decode_9100054b :
    Arm64.decode 0x9100054b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 1 false) := rfl

theorem decode_eb0500ff :
    Arm64.decode 0xeb0500ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 5) .LSL 0) := rfl

theorem decode_540006c0 :
    Arm64.decode 0x540006c0 = some (.bCond .EQ 216) := rfl

theorem decode_9100094b :
    Arm64.decode 0x9100094b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 2 false) := rfl

theorem decode_91000d4b :
    Arm64.decode 0x91000d4b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 3 false) := rfl

theorem decode_8b07014a :
    Arm64.decode 0x8b07014a = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 7) .LSL 0) := rfl

theorem decode_9100114a :
    Arm64.decode 0x9100114a = some (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 4 false) := rfl

theorem decode_17ffffef :
    Arm64.decode 0x17ffffef = some (.b (-68)) := rfl

theorem decode_f100051f :
    Arm64.decode 0xf100051f = some (.addSubImm .W64 .SUBS .xzr (.gpr 8) 1 false) := rfl

theorem decode_54000580 :
    Arm64.decode 0x54000580 = some (.bCond .EQ 176) := rfl

theorem decode_f10034bf :
    Arm64.decode 0xf10034bf = some (.addSubImm .W64 .SUBS .xzr (.gpr 5) 13 false) := rfl

theorem decode_54000160 :
    Arm64.decode 0x54000160 = some (.bCond .EQ 44) := rfl

theorem decode_f100e4bf :
    Arm64.decode 0xf100e4bf = some (.addSubImm .W64 .SUBS .xzr (.gpr 5) 57 false) := rfl

theorem decode_54000508 :
    Arm64.decode 0x54000508 = some (.bCond .HI 160) := rfl

theorem decode_d2988067 :
    Arm64.decode 0xd2988067 = some (.moveWide .W64 .MOVZ (.gpr 7) 50179 0) := rfl

theorem decode_f2a00727 :
    Arm64.decode 0xf2a00727 = some (.moveWide .W64 .MOVK (.gpr 7) 57 16) := rfl

theorem decode_f2c7c007 :
    Arm64.decode 0xf2c7c007 = some (.moveWide .W64 .MOVK (.gpr 7) 15872 32) := rfl

theorem decode_f2e04147 :
    Arm64.decode 0xf2e04147 = some (.moveWide .W64 .MOVK (.gpr 7) 522 48) := rfl

theorem decode_9ac524e7 :
    Arm64.decode 0x9ac524e7 = some (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 7) (.gpr 5)) := rfl

theorem decode_f24000ff :
    Arm64.decode 0xf24000ff = some (.logicalImm .W64 .ANDS .xzr (.gpr 7) 1) := rfl

theorem decode_54000401 :
    Arm64.decode 0x54000401 = some (.bCond .NE 128) := rfl

theorem decode_14000020 :
    Arm64.decode 0x14000020 = some (.b 128) := rfl

theorem decode_d2802648 :
    Arm64.decode 0xd2802648 = some (.moveWide .W64 .MOVZ (.gpr 8) 306 0) := rfl

theorem decode_9100202a :
    Arm64.decode 0x9100202a = some (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 8 false) := rfl

theorem decode_eb06015f :
    Arm64.decode 0xeb06015f = some (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 6) .LSL 0) := rfl

theorem decode_54000388 :
    Arm64.decode 0x54000388 = some (.bCond .HI 112) := rfl

theorem decode_9100102b :
    Arm64.decode 0x9100102b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 4 false) := rfl

theorem decode_9100142b :
    Arm64.decode 0x9100142b = some (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 5 false) := rfl

theorem decode_54000281 :
    Arm64.decode 0x54000281 = some (.bCond .NE 80) := rfl

theorem decode_9100182a :
    Arm64.decode 0x9100182a = some (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 6 false) := rfl

theorem decode_8b0a00e7 :
    Arm64.decode 0x8b0a00e7 = some (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 10) .LSL 0) := rfl

theorem decode_eb0600ff :
    Arm64.decode 0xeb0600ff = some (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0) := rfl

theorem decode_54000201 :
    Arm64.decode 0x54000201 = some (.bCond .NE 64) := rfl

theorem decode_d2802508 :
    Arm64.decode 0xd2802508 = some (.moveWide .W64 .MOVZ (.gpr 8) 296 0) := rfl

theorem decode_f1100cff :
    Arm64.decode 0xf1100cff = some (.addSubImm .W64 .SUBS .xzr (.gpr 7) 1027 false) := rfl

theorem decode_540000a0 :
    Arm64.decode 0x540000a0 = some (.bCond .EQ 20) := rfl

theorem decode_9100094a :
    Arm64.decode 0x9100094a = some (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 2 false) := rfl

theorem decode_54fffee1 :
    Arm64.decode 0x54fffee1 = some (.bCond .NE (-36)) := rfl

theorem decode_14000004 :
    Arm64.decode 0x14000004 = some (.b 16) := rfl

theorem decode_d2800008 :
    Arm64.decode 0xd2800008 = some (.moveWide .W64 .MOVZ (.gpr 8) 0 0) := rfl

theorem decode_14000002 :
    Arm64.decode 0x14000002 = some (.b 8) := rfl

theorem decode_aa0603e1 :
    Arm64.decode 0xaa0603e1 = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 6) .LSL 0) := rfl

theorem decode_17ffffaa :
    Arm64.decode 0x17ffffaa = some (.b (-344)) := rfl

theorem decode_54000041 :
    Arm64.decode 0x54000041 = some (.bCond .NE 8) := rfl

theorem decode_f9000048 :
    Arm64.decode 0xf9000048 = some (.str .X64 (.gpr 8) (.Offset (.gpr 2) 0)) := rfl

theorem decode_d2800000 :
    Arm64.decode 0xd2800000 = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := rfl

theorem decode_d65f03c0 :
    Arm64.decode 0xd65f03c0 = some (.ret (.gpr 30)) := rfl

end Quic.OnCR.ARM64
