import Expected.QuicReseedARM64Entry
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

set_option linter.unusedSimpArgs false
abbrev reg := Quic.HeapFree.ARM64.reg

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))


def op7 (s : State) : State :=
  {s with sp := s.sp-96, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 96 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 9 88, pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 88 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 9 24, pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 24 0) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 9 64, pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 64 0) s = op12 s := by
  evaluateScalar op12
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 0 s.sp, pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op22 s := by
  evaluateScalar op22
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op23 (s : State) : State :=
  {s with regs := s.regs.write 1 (key s), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 27) 224 false) s = op23 s := by
  evaluateScalar op23
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op24 (delta : Address) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+delta}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.bl delta) s = op24 delta s := by
  evaluateScalar op24
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op25 (s : State) : State :=
  {s with sp := s.sp+96, pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 96 false) s = op25 s := by
  evaluateScalar op25
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def putWord (s : State) (o : Address) :=
  {s with mem := s.mem.write64 (s.sp + o) (reg s 9), pc := s.pc+4}

theorem putWord_eq (pr : Program) (s : State) (o : Address) (al : s.spAligned = true)
    (can : s.mem.canWrite (s.sp + o) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp o)) s = putWord s o := by
  evaluateScalar putWord
  all_goals try rfl

def getPair (s : State) (p : Address) :=
  {s with regs := (s.regs.write 9 (s.mem.read64 p)).write 10 (s.mem.read64 (p+8)), pc := s.pc+4}

theorem getPair_eq (pr : Program) (s : State) (r : BitVec 5) (o p : Address)
    (eq : s.readReg64 (.gpr r) + o = p)
    (lo : s.mem.canRead p 8 = true) (hi : s.mem.canRead (p+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr r) o)) s = getPair s p := by
  subst p
  change (if !(s.mem.canRead (s.readReg64 (.gpr r) + o) 8 && s.mem.canRead (s.readReg64 (.gpr r) + o + 8) 8) then _ else _) = _
  rw [lo,hi]
  rfl

def putPair (s : State) (o : Address) :=
  {s with mem := (s.mem.write64 (s.sp + o) (reg s 9)).write64 (s.sp + o + 8) (reg s 10), pc := s.pc+4}

theorem putPair_eq (pr : Program) (s : State) (o : Address) (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + o) 8 = true) (hi : s.mem.canWrite (s.sp + o + 8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp o)) s = putPair s o := by
  change (if !s.spAligned then _ else _) = _
  rw [al]
  change (if !(s.mem.canWrite (s.sp + o) 8 && s.mem.canWrite (s.sp + o + 8) 8) then _ else _) = _
  rw [lo,hi]
  rfl

end Quic.Reseed.ARM64
