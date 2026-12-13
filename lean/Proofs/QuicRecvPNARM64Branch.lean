import Proofs.QuicRecvPNARM64Scan

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem neutralStep {os : OS} {l : Load os.profile} {s t : State}
    {i : Instr} (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (decodes : instAt site = some i) (eval : (slice l .recv).evalInst i s = t)
    (obs : observe i s = plain l.actualEntry (4 * site.val))
    (noCall : callsAt l i s t = []) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] t := by
  have edge := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site) (fetchRecv ready site pc decodes)
    (recvScalar site decodes) (Fragment.done ((slice l .recv).evalInst i s))
  simpa only [eval, obs, noCall, List.nil_append] using edge

theorem advanceAt {s : State} {base : Address} {off : Nat} (pc : s.pc = addr base off) :
    s.advancePC.pc = addr base (off + 4) := by
  simp [pc, State.advancePC, addr, BitVec.ofNat_add, BitVec.add_assoc]

def w (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

def cmp (a b : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

def withCmp (s : State) (a b : BitVec 5) : State :=
  (s.setPState (flags (w s a) (w s b))).advancePC

theorem compare {os : OS} {l : Load os.profile} {s : State} (site : Fin 70)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (a b : BitVec 5) (decodes : instAt site = some (cmp a b)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] (withCmp s a b) := by
  apply neutralStep site ready pc decodes
  · simp [cmp, withCmp, flags, w, Program.evalInst, execInstWithSvc, evalAddSub,
      shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64]
  · simp [cmp, observe, plain, pc]
  · rfl

theorem cmpAt {s : State} {base : Address} {off : Nat} (pc : s.pc = addr base off)
    (a b : BitVec 5) :
    (withCmp s a b).pc = addr base (off + 4) := advanceAt pc

private theorem subWord (a b : Word) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_omega

theorem same (a b : Word) : (flags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subWord]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

inductive Condition where
  | above | atLeast | unequal

def Condition.code : Condition → CondCode
  | .above => .HI
  | .atLeast => .CS
  | .unequal => .NE

def Condition.test (a b : Word) : Condition → Bool
  | .above => decide (b.toNat < a.toNat)
  | .atLeast => decide (b.toNat ≤ a.toNat)
  | .unequal => decide (a ≠ b)

theorem condition (a b : Word) (c : Condition) :
    ConditionHolds c.code (flags a b) = c.test a b := by
  cases c with
  | atLeast => exact carry a b
  | unequal =>
    simp [Condition.code, Condition.test, ConditionHolds, same]
  | above =>
    simp only [Condition.code, Condition.test, ConditionHolds, carry, same]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    have eqNat : a = b ↔ a.toNat = b.toNat :=
      ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    rw [eqNat]
    omega

theorem branch {os : OS} {l : Load os.profile} {s : State} (site : Fin 70)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (c : Condition) (offset : Word) (a b : Word)
    (ps : s.pstate = flags a b)
    (decodes : instAt site = some (.bCond c.code offset)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] []
      (if c.test a b then s.setPC (s.pc + offset) else s.advancePC) := by
  apply neutralStep site ready pc decodes
  · simp [Program.evalInst, execInstWithSvc, ps, condition]
  · simp [observe, plain, pc]
  · rfl

theorem minusOne {os : OS} {l : Load os.profile} {s : State} (site : Fin 70)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val)) (d r : BitVec 5)
    (decodes : instAt site = some (.addSubImm .W64 .SUB (.gpr d) (.gpr r) 1 false)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] []
      ((s.writeReg64 (.gpr d) (w s r - 1)).advancePC) := by
  apply neutralStep site ready pc decodes
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, w]
    exact congrArg (fun value => (s.writeReg64 (.gpr d) value).advancePC) (subWord (w s r) 1)
  · simp [observe, plain, pc]
  · rfl

theorem plusOne {os : OS} {l : Load os.profile} {s : State} (site : Fin 70)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val)) (d r : BitVec 5)
    (decodes : instAt site = some (.addSubImm .W64 .ADD (.gpr d) (.gpr r) 1 false)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] []
      ((s.writeReg64 (.gpr d) (w s r + 1)).advancePC) := by
  apply neutralStep site ready pc decodes
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, addWord, State.readReg, State.writeReg, w]
  · simp [observe, plain, pc]
  · rfl

theorem jump {os : OS} {l : Load os.profile} {s : State} (site : Fin 70)
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val)) (offset : Word)
    (decodes : instAt site = some (.b offset)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] (s.setPC (s.pc + offset)) := by
  apply neutralStep site ready pc decodes
  · rfl
  · simp [observe, plain, pc]
  · rfl

def branchResult (s : State) (c : Condition) (offset a b : Word) : State :=
  if c.test a b then s.setPC (s.pc + offset) else s.advancePC

def cmpBranchResult (s : State) (a b : BitVec 5) (c : Condition) (offset : Word) : State :=
  branchResult (withCmp s a b) c offset (w s a) (w s b)

theorem compareBranch {os : OS} {l : Load os.profile} {s : State} (i j : Fin 70)
    (adjacent : j.val = i.val + 1) (ready : Ready l s)
    (pc : s.pc = addr l.actualEntry (4 * i.val))
    (a b : BitVec 5) (c : Condition) (offset : Word)
    (compareWord : instAt i = some (cmp a b))
    (branchWord : instAt j = some (.bCond c.code offset)) :
    Fragment l s [plain l.actualEntry (4 * i.val), plain l.actualEntry (4 * j.val)] []
      (cmpBranchResult s a b c offset) := by
  let mid := withCmp s a b
  have atMid : mid.pc = addr l.actualEntry (4 * j.val) := by
    unfold mid
    rw [cmpAt pc, show 4 * i.val + 4 = 4 * j.val by omega]
  have readyMid : Ready l mid := readyTransport ready rfl rfl
  exact (compare i ready pc a b compareWord).append
    (branch j readyMid atMid c offset (w s a) (w s b) rfl branchWord)

structure SameRegisters (s t : State) : Prop where
  general : t.regs = s.regs
  sp : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

theorem cmpBranchKeeps (s : State) (a b : BitVec 5) (c : Condition) (offset : Word) :
    SameRegisters s (cmpBranchResult s a b c offset) := by
  unfold cmpBranchResult branchResult
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem cmpBranchPC {s : State} {base : Address} {off : Nat} (pc : s.pc = addr base off)
    (a b : BitVec 5) (c : Condition) (offset : Word) :
    (cmpBranchResult s a b c offset).pc =
      if c.test (w s a) (w s b) then addr base (off + 4) + offset
      else addr base (off + 8) := by
  unfold cmpBranchResult branchResult
  split
  · change (withCmp s a b).pc + offset = _
    rw [cmpAt pc]
  · exact advanceAt (cmpAt pc a b)

end Quic.RecvPN.ARM64
