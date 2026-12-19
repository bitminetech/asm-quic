import Proofs.QuicOnCRARM64Decode

namespace Quic.OnCR.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

private theorem leftComm (x y z : BitVec 64) : x + (y + z) = y + (x + z) := by ac_rfl

def opf9400423 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem opf9400423_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 8)) s = opf9400423 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400423
  all_goals try rfl

def opf9400021 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem opf9400021_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = opf9400021 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400021
  all_goals try rfl

def opeb03003f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb03003f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0) s = opeb03003f s := by
  evaluateScalar opeb03003f
  all_goals try rfl

def op54000e22 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+452} else {s with pc := s.pc+4}

theorem op54000e22_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 452) s = op54000e22 s := by
  evaluateScalar op54000e22
  all_goals try rfl

def op38616807 (s : State) : State :=
  {s with regs := s.regs.write 7 ((s.mem.read8 (reg s 0+reg s 1)).setWidth 64), pc := s.pc+4}

theorem op38616807_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) s = op38616807 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38616807
  all_goals try rfl

def opd2802da8 (s : State) : State :=
  {s with regs := s.regs.write 8 (365), pc := s.pc+4}

theorem opd2802da8_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 365 0) s = opd2802da8 s := by
  evaluateScalar opd2802da8
  all_goals try rfl

def opf10000ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(0)) true).2, pc := s.pc+4}

theorem opf10000ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 7) 0 false) s = opf10000ff s := by
  evaluateScalar opf10000ff
  all_goals try rfl

def op54000040 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000040_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 8) s = op54000040 s := by
  evaluateScalar op54000040
  all_goals try rfl

def opd28025e8 (s : State) : State :=
  {s with regs := s.regs.write 8 (303), pc := s.pc+4}

theorem opd28025e8_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 303 0) s = opd28025e8 s := by
  evaluateScalar opd28025e8
  all_goals try rfl

def op8b070021 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 + reg s 7), pc := s.pc+4}

theorem op8b070021_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 7) .LSL 0) s = op8b070021 s := by
  evaluateScalar op8b070021
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91000421 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 + 1), pc := s.pc+4}

theorem op91000421_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 1 false) s = op91000421 s := by
  evaluateScalar op91000421
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91000824 (s : State) : State :=
  {s with regs := s.regs.write 4 (reg s 1 + 2), pc := s.pc+4}

theorem op91000824_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 2 false) s = op91000824 s := by
  evaluateScalar op91000824
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb03009f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 4) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb03009f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0) s = opeb03009f s := by
  evaluateScalar opeb03009f
  all_goals try rfl

def op54000ce8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+412} else {s with pc := s.pc+4}

theorem op54000ce8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 412) s = op54000ce8 s := by
  evaluateScalar op54000ce8
  all_goals try rfl

def op38616806 (s : State) : State :=
  {s with regs := s.regs.write 6 ((s.mem.read8 (reg s 0+reg s 1)).setWidth 64), pc := s.pc+4}

theorem op38616806_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) s = op38616806 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38616806
  all_goals try rfl

def opd378dcc6 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 6 <<< 8), pc := s.pc+4}

theorem opd378dcc6_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 6) (.gpr 6) 56 55) s = opd378dcc6 s := by
  evaluateScalar opd378dcc6
  all_goals try rfl

def op9100042b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 1 + 1), pc := s.pc+4}

theorem op9100042b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 1 false) s = op9100042b s := by
  evaluateScalar op9100042b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op386b6809 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 0+reg s 11)).setWidth 64), pc := s.pc+4}

theorem op386b6809_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)) s = op386b6809 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386b6809
  all_goals try rfl

def op8b0900c6 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 6 + reg s 9), pc := s.pc+4}

theorem op8b0900c6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 9) .LSL 0) s = op8b0900c6 s := by
  evaluateScalar op8b0900c6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0400c6 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 6 + reg s 4), pc := s.pc+4}

theorem op8b0400c6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 4) .LSL 0) s = op8b0400c6 s := by
  evaluateScalar op8b0400c6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0300df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 6) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb0300df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0) s = opeb0300df s := by
  evaluateScalar opeb0300df
  all_goals try rfl

def op54000be8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+380} else {s with pc := s.pc+4}

theorem op54000be8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 380) s = op54000be8 s := by
  evaluateScalar op54000be8
  all_goals try rfl

def opd2800028 (s : State) : State :=
  {s with regs := s.regs.write 8 (1), pc := s.pc+4}

theorem opd2800028_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 1 0) s = opd2800028 s := by
  evaluateScalar opd2800028
  all_goals try rfl

def opaa0603e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (reg s 6), pc := s.pc+4}

theorem opaa0603e3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 6) .LSL 0) s = opaa0603e3 s := by
  evaluateScalar opaa0603e3
  all_goals try rfl

def opaa0403e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 4), pc := s.pc+4}

theorem opaa0403e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0) s = opaa0403e1 s := by
  evaluateScalar opaa0403e1
  all_goals try rfl

def op54000ac0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+344} else {s with pc := s.pc+4}

theorem op54000ac0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 344) s = op54000ac0 s := by
  evaluateScalar op54000ac0
  all_goals try rfl

def op91001026 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 1 + 4), pc := s.pc+4}

theorem op91001026_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 1) 4 false) s = op91001026 s := by
  evaluateScalar op91001026
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op54000aa8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+340} else {s with pc := s.pc+4}

theorem op54000aa8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 340) s = op54000aa8 s := by
  evaluateScalar op54000aa8
  all_goals try rfl

def op38616805 (s : State) : State :=
  {s with regs := s.regs.write 5 ((s.mem.read8 (reg s 0+reg s 1)).setWidth 64), pc := s.pc+4}

theorem op38616805_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 5) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)) s = op38616805 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38616805
  all_goals try rfl

def opd378dca5 (s : State) : State :=
  {s with regs := s.regs.write 5 (reg s 5 <<< 8), pc := s.pc+4}

theorem opd378dca5_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 56 55) s = opd378dca5 s := by
  evaluateScalar opd378dca5
  all_goals try rfl

def op8b0900a5 (s : State) : State :=
  {s with regs := s.regs.write 5 (reg s 5 + reg s 9), pc := s.pc+4}

theorem op8b0900a5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0) s = op8b0900a5 s := by
  evaluateScalar op8b0900a5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9100082b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 1 + 2), pc := s.pc+4}

theorem op9100082b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 2 false) s = op9100082b s := by
  evaluateScalar op9100082b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op386b6807 (s : State) : State :=
  {s with regs := s.regs.write 7 ((s.mem.read8 (reg s 0+reg s 11)).setWidth 64), pc := s.pc+4}

theorem op386b6807_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)) s = op386b6807 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386b6807
  all_goals try rfl

def opd378dce7 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 7 <<< 8), pc := s.pc+4}

theorem opd378dce7_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55) s = opd378dce7 s := by
  evaluateScalar opd378dce7
  all_goals try rfl

def op91000c2b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 1 + 3), pc := s.pc+4}

theorem op91000c2b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 3 false) s = op91000c2b s := by
  evaluateScalar op91000c2b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0900e7 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 7 + reg s 9), pc := s.pc+4}

theorem op8b0900e7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0) s = op8b0900e7 s := by
  evaluateScalar op8b0900e7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0700c6 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 6 + reg s 7), pc := s.pc+4}

theorem op8b0700c6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 7) .LSL 0) s = op8b0700c6 s := by
  evaluateScalar op8b0700c6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op540008e8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+284} else {s with pc := s.pc+4}

theorem op540008e8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 284) s = op540008e8 s := by
  evaluateScalar op540008e8
  all_goals try rfl

def opf104bd1f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 8) (~~~(303)) true).2, pc := s.pc+4}

theorem opf104bd1f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 8) 303 false) s = opf104bd1f s := by
  evaluateScalar opf104bd1f
  all_goals try rfl

def op54000820 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+260} else {s with pc := s.pc+4}

theorem op54000820_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 260) s = op54000820 s := by
  evaluateScalar op54000820
  all_goals try rfl

def opaa0403ea (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 4), pc := s.pc+4}

theorem opaa0403ea_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 4) .LSL 0) s = opaa0403ea s := by
  evaluateScalar opaa0403ea
  all_goals try rfl

def opeb01015f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 1)) true).2, pc := s.pc+4}

theorem opeb01015f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 1) .LSL 0) s = opeb01015f s := by
  evaluateScalar opeb01015f
  all_goals try rfl

def op54000220 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+68} else {s with pc := s.pc+4}

theorem op54000220_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 68) s = op54000220 s := by
  evaluateScalar op54000220
  all_goals try rfl

def op386a6807 (s : State) : State :=
  {s with regs := s.regs.write 7 ((s.mem.read8 (reg s 0+reg s 10)).setWidth 64), pc := s.pc+4}

theorem op386a6807_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 10) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 10) .UXTX 0)) s = op386a6807 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386a6807
  all_goals try rfl

def op9100054b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 10 + 1), pc := s.pc+4}

theorem op9100054b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 1 false) s = op9100054b s := by
  evaluateScalar op9100054b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0500ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(reg s 5)) true).2, pc := s.pc+4}

theorem opeb0500ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 5) .LSL 0) s = opeb0500ff s := by
  evaluateScalar opeb0500ff
  all_goals try rfl

def op540006c0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+216} else {s with pc := s.pc+4}

theorem op540006c0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 216) s = op540006c0 s := by
  evaluateScalar op540006c0
  all_goals try rfl

def op9100094b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 10 + 2), pc := s.pc+4}

theorem op9100094b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 2 false) s = op9100094b s := by
  evaluateScalar op9100094b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91000d4b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 10 + 3), pc := s.pc+4}

theorem op91000d4b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 3 false) s = op91000d4b s := by
  evaluateScalar op91000d4b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b07014a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 + reg s 7), pc := s.pc+4}

theorem op8b07014a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 7) .LSL 0) s = op8b07014a s := by
  evaluateScalar op8b07014a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9100114a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 + 4), pc := s.pc+4}

theorem op9100114a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 4 false) s = op9100114a s := by
  evaluateScalar op9100114a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op17ffffef (s : State) : State :=
  {s with pc := s.pc-68}

theorem op17ffffef_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-68)) s = op17ffffef s := by
  evaluateScalar op17ffffef
  all_goals try rfl

def opf100051f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 8) (~~~(1)) true).2, pc := s.pc+4}

theorem opf100051f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 8) 1 false) s = opf100051f s := by
  evaluateScalar opf100051f
  all_goals try rfl

def op54000580 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+176} else {s with pc := s.pc+4}

theorem op54000580_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 176) s = op54000580 s := by
  evaluateScalar op54000580
  all_goals try rfl

def opf10034bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(13)) true).2, pc := s.pc+4}

theorem opf10034bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 5) 13 false) s = opf10034bf s := by
  evaluateScalar opf10034bf
  all_goals try rfl

def op54000160 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem op54000160_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 44) s = op54000160 s := by
  evaluateScalar op54000160
  all_goals try rfl

def opf100e4bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(57)) true).2, pc := s.pc+4}

theorem opf100e4bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 5) 57 false) s = opf100e4bf s := by
  evaluateScalar opf100e4bf
  all_goals try rfl

def op54000508 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+160} else {s with pc := s.pc+4}

theorem op54000508_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 160) s = op54000508 s := by
  evaluateScalar op54000508
  all_goals try rfl

def opd2988067 (s : State) : State :=
  {s with regs := s.regs.write 7 (50179), pc := s.pc+4}

theorem opd2988067_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 50179 0) s = opd2988067 s := by
  evaluateScalar opd2988067
  all_goals try rfl

def opf2a00727 (s : State) : State :=
  {s with regs := s.regs.write 7 ((reg s 7 &&& ~~~(65535#64 <<< 16)) ||| (57#64 <<< 16)), pc := s.pc+4}

theorem opf2a00727_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 7) 57 16) s = opf2a00727 s := by
  evaluateScalar opf2a00727
  all_goals try rfl

def opf2c7c007 (s : State) : State :=
  {s with regs := s.regs.write 7 ((reg s 7 &&& ~~~(65535#64 <<< 32)) ||| (15872#64 <<< 32)), pc := s.pc+4}

theorem opf2c7c007_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 7) 15872 32) s = opf2c7c007 s := by
  evaluateScalar opf2c7c007
  all_goals try rfl

def opf2e04147 (s : State) : State :=
  {s with regs := s.regs.write 7 ((reg s 7 &&& ~~~(65535#64 <<< 48)) ||| (522#64 <<< 48)), pc := s.pc+4}

theorem opf2e04147_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 7) 522 48) s = opf2e04147 s := by
  evaluateScalar opf2e04147
  all_goals try rfl

def op9ac524e7 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 7 >>> ((reg s 5).toNat % 64)), pc := s.pc+4}

theorem op9ac524e7_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 7) (.gpr 5)) s = op9ac524e7 s := by
  evaluateScalar op9ac524e7
  all_goals try rfl

def opf24000ff (s : State) : State :=
  {s with pstate := {n := (reg s 7 &&& 1#64).msb, z := ((reg s 7 &&& 1#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf24000ff_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 7) 1) s = opf24000ff s := by
  evaluateScalar opf24000ff
  all_goals try rfl

def op54000401 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+128} else {s with pc := s.pc+4}

theorem op54000401_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 128) s = op54000401 s := by
  evaluateScalar op54000401
  all_goals try rfl

def op14000020 (s : State) : State :=
  {s with pc := s.pc+128}

theorem op14000020_eq (pr : Program) (s : State) :
    pr.evalInst (.b 128) s = op14000020 s := by
  evaluateScalar op14000020
  all_goals try rfl

def opd2802648 (s : State) : State :=
  {s with regs := s.regs.write 8 (306), pc := s.pc+4}

theorem opd2802648_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 306 0) s = opd2802648 s := by
  evaluateScalar opd2802648
  all_goals try rfl

def op9100202a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 1 + 8), pc := s.pc+4}

theorem op9100202a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 8 false) s = op9100202a s := by
  evaluateScalar op9100202a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb06015f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 6)) true).2, pc := s.pc+4}

theorem opeb06015f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 6) .LSL 0) s = opeb06015f s := by
  evaluateScalar opeb06015f
  all_goals try rfl

def op54000388 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+112} else {s with pc := s.pc+4}

theorem op54000388_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 112) s = op54000388 s := by
  evaluateScalar op54000388
  all_goals try rfl

def op9100102b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 1 + 4), pc := s.pc+4}

theorem op9100102b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 4 false) s = op9100102b s := by
  evaluateScalar op9100102b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9100142b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 1 + 5), pc := s.pc+4}

theorem op9100142b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 5 false) s = op9100142b s := by
  evaluateScalar op9100142b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op54000281 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+80} else {s with pc := s.pc+4}

theorem op54000281_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 80) s = op54000281 s := by
  evaluateScalar op54000281
  all_goals try rfl

def op9100182a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 1 + 6), pc := s.pc+4}

theorem op9100182a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 6 false) s = op9100182a s := by
  evaluateScalar op9100182a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0a00e7 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 7 + reg s 10), pc := s.pc+4}

theorem op8b0a00e7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 10) .LSL 0) s = op8b0a00e7 s := by
  evaluateScalar op8b0a00e7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0600ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(reg s 6)) true).2, pc := s.pc+4}

theorem opeb0600ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0) s = opeb0600ff s := by
  evaluateScalar opeb0600ff
  all_goals try rfl

def op54000201 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+64} else {s with pc := s.pc+4}

theorem op54000201_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 64) s = op54000201 s := by
  evaluateScalar op54000201
  all_goals try rfl

def opd2802508 (s : State) : State :=
  {s with regs := s.regs.write 8 (296), pc := s.pc+4}

theorem opd2802508_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 296 0) s = opd2802508 s := by
  evaluateScalar opd2802508
  all_goals try rfl

def opf1100cff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(1027)) true).2, pc := s.pc+4}

theorem opf1100cff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 7) 1027 false) s = opf1100cff s := by
  evaluateScalar opf1100cff
  all_goals try rfl

def op540000a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 20) s = op540000a0 s := by
  evaluateScalar op540000a0
  all_goals try rfl

def op9100094a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 + 2), pc := s.pc+4}

theorem op9100094a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 2 false) s = op9100094a s := by
  evaluateScalar op9100094a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op54fffee1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc-36} else {s with pc := s.pc+4}

theorem op54fffee1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-36)) s = op54fffee1 s := by
  evaluateScalar op54fffee1
  all_goals try rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl

def opd2800008 (s : State) : State :=
  {s with regs := s.regs.write 8 (0), pc := s.pc+4}

theorem opd2800008_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 0 0) s = opd2800008 s := by
  evaluateScalar opd2800008
  all_goals try rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def opaa0603e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 6), pc := s.pc+4}

theorem opaa0603e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 6) .LSL 0) s = opaa0603e1 s := by
  evaluateScalar opaa0603e1
  all_goals try rfl

def op17ffffaa (s : State) : State :=
  {s with pc := s.pc-344}

theorem op17ffffaa_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-344)) s = op17ffffaa s := by
  evaluateScalar op17ffffaa
  all_goals try rfl

def op54000041 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000041_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 8) s = op54000041 s := by
  evaluateScalar op54000041
  all_goals try rfl

def opf9000048 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 2) (reg s 8), pc := s.pc+4}

theorem opf9000048_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 2) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 8) (.Offset (.gpr 2) 0)) s = opf9000048 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000048
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl


end Quic.OnCR.ARM64
