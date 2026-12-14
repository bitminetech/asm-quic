import Proofs.QuicShellInitARM64

namespace Quic.ShellInit.ARM64
open Arm64 hiding TraceEvent
open Quic.ShellSockaddr (Address OS TraceEvent Within Apart)

set_option maxRecDepth 14000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

def put (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

private def store (s : State) (m : Memory) (pc : Address) : State :=
  (s.setMem m).setPC pc

private theorem advance (base : Address) (i : Nat) : atSite base i + 4#64 = atSite base (i+1) := by
  unfold atSite
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem evalLoad64 (p : Program) (s : State) (dst src : BitVec 5) (off : Address)
    (allow : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      put s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (s.pc+4#64) := by
  change (if !(s.mem.canRead _ 8) then _ else _) = _
  rw [allow]
  rfl

private theorem evalStore (p : Program) (s : State) (src : Reg) (ptr : BitVec 5)
    (off : Address) (size : MemWidth)
    (allow : s.mem.canWrite (s.readReg64 (.gpr ptr) + off) size.bytes = true) :
    p.evalInst (.str size src (.Offset (.gpr ptr) off)) s =
      store s (s.mem.writeSized size (s.readReg64 (.gpr ptr) + off) (s.readReg64 src)) (s.pc+4#64) := by
  change (if !(s.mem.canWrite _ size.bytes) then _ else _) = _
  rw [allow]
  rfl


def compare (a b : Address) : PState := (AddWithCarry64 a (~~~b) true).2

@[simp] private theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (compare a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem compareReg (p : Program) (s : State) (a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compare (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compare]


private theorem mov (p : Program) (s : State) (rd : BitVec 5) (v : BitVec 16) :
    p.evalInst (.moveWide .W64 .MOVZ (.gpr rd) v 0) s =
      put s rd (v.zeroExtend 64) (s.pc + 4#64) := by
  change (s.writeReg .W64 (.gpr rd) ((v.zeroExtend 64) <<< (0 : Nat))).advancePC = _
  rw [BitVec.shiftLeft_zero]
  rfl

def value (s : State) := s.mem.read64 (s.readReg64 .x0)
def start (b : Address) (s : State) := enter b s 7
def q8 (b : Address) (s : State) := put (start b s) 9 (value s) (atSite b 8)
def q9 (b : Address) (s : State) := put (q8 b s) 10 176 (atSite b 9)
def q10 (b : Address) (s : State) :=
  ((q9 b s).setPState (compare (value s) 176)).setPC (atSite b 10)
def q11 (b : Address) (s : State) := put (q10 b s) 1 (s.readReg64 .x0) (atSite b 11)
def q12 (b : Address) (s : State) := put (q11 b s) 0 1 (atSite b 12)

def ready (b : Address) (s : State) (m : Memory) (v : Address) :=
  put ((q11 b s).setMem m) 0 v (atSite b 15)

def finalMem (s : State) (n : Nat) :=
  if n < required then saveWords s 12 else (saveWords s 12).write64 (s.readReg64 .x0 + 8) 0

def bodyTrace (b : Address) (s : State) (short : Bool) : List TraceEvent :=
  [(atSite b 7,some (s.readReg64 .x0,8),none), (atSite b 8,none,none), (atSite b 9,none,none),
   (atSite b 10,none,none), (atSite b 11,none,none), (atSite b 12,none,none)] ++
   if short then [] else [(atSite b 13,none,some (s.readReg64 .x0 + 8,8)),(atSite b 14,none,none)]

theorem body {os b s n} (e : Entry os b n s) :
    Fetched (program os b) (enter b s 7) (bodyTrace b s (decide (n < required)))
      (ready b s (finalMem s n) (result n)) ∧ Storage s n (finalMem s n) 12 ∧
      Written n (s.readReg64 .x0) (finalMem s n).read8 := by
  have f := stored e 12 (by decide)
  have p7 : Fetched (program os b) (start b s) [(atSite b 7,some (s.readReg64 .x0,8),none)] (q8 b s) := by
    refine retired (t := start b s) (stepIndex := 7) e f.safe e.running rfl (by simp [words])
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0#64)) (by cases os <;> decide +kernel) ?_ ?_
    · change (atSite b 7,some (s.readReg64 .x0 + 0#64,8),none) = _
      rw [BitVec.add_zero]
    · have grant : (start b s).mem.canRead ((start b s).readReg64 (.gpr 0) + 0#64) 8 = true := by
        rw [BitVec.add_zero]; exact f.readable _ e.readSize
      rw [evalLoad64 _ _ _ _ _ grant,BitVec.add_zero]
      change put _ _ ((saveWords s 12).read64 (s.readReg64 .x0)) (atSite b 7 + 4#64) = _
      rw [f.header,advance]
      rfl
  have p8 : Fetched (program os b) (q8 b s) [(atSite b 8,none,none)] (q9 b s) := by
    refine retired (t := q8 b s) (stepIndex := 8) e f.safe e.running rfl (by simp [words])
      (i := .moveWide .W64 .MOVZ (.gpr 10) 176 0) (by cases os <;> decide +kernel) ?_ ?_
    · rfl
    · rw [mov]
      change put _ _ _ (atSite b 8 + 4#64) = _
      rw [advance]; rfl
  have p9 : Fetched (program os b) (q9 b s) [(atSite b 9,none,none)] (q10 b s) := by
    refine retired (t := q9 b s) (stepIndex := 9) e f.safe e.running rfl (by simp [words])
      (i := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) (by cases os <;> decide +kernel) ?_ ?_
    · rfl
    · rw [compareReg]
      change ((q9 b s).setPState (compare (value s) 176)).setPC (atSite b 9 + 4#64) = _
      rw [advance]; rfl
  have p10 : Fetched (program os b) (q10 b s) [(atSite b 10,none,none)] (q11 b s) := by
    refine retired (t := q10 b s) (stepIndex := 10) e f.safe e.running rfl (by simp [words])
      (i := .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0) (by cases os <;> decide +kernel) ?_ ?_
    · rfl
    · change put _ 1 (0#64 ||| (s.readReg64 .x0 <<< (0 : Nat))) (atSite b 10 + 4#64) = _
      rw [advance,BitVec.shiftLeft_zero, BitVec.zero_or]; rfl
  have p11 : Fetched (program os b) (q11 b s) [(atSite b 11,none,none)] (q12 b s) := by
    refine retired (t := q11 b s) (stepIndex := 11) e f.safe e.running rfl (by simp [words])
      (i := .moveWide .W64 .MOVZ (.gpr 0) 1 0) (by cases os <;> decide +kernel) ?_ ?_
    · rfl
    · rw [mov _ _ 0]
      change put _ _ _ (atSite b 11 + 4#64) = _
      rw [advance]; rfl

  let q := q12 b s
  have p12 : Fetched (program os b) q [(atSite b 12,none,none)]
      (q.setPC (atSite b (if n < required then 15 else 13))) := by
    refine retired (t := q) (stepIndex := 12) e f.safe e.running rfl (by simp [words])
      (i := .bCond .CC 12) (by cases os <;> decide +kernel) rfl ?_
    have flag : ConditionHolds .CC q.pstate = decide (n < required) := by
      change ConditionHolds .CC (compare (s.mem.read64 (s.readReg64 .x0)) 176) = _
      rw [compareCC,e.size]; rfl
    change (if ConditionHolds .CC q.pstate then q.setPC (atSite b 12 + 12) else q.advancePC) = _
    rw [flag]
    by_cases small : n < required
    · simp [small,atSite,BitVec.add_assoc]
    · simp only [small,decide_false,Bool.false_eq_true,ite_false]
      change q.setPC (atSite b 12 + 4#64) = _
      rw [advance]
  have pre := p7.append (p8.append (p9.append (p10.append (p11.append p12))))
  by_cases small : n < required
  · rw [if_pos small] at pre
    rw [finalMem,if_pos small,result,if_pos small]
    refine ⟨?_, f, fun h => False.elim (Nat.not_lt.mpr h small)⟩
    simp only [bodyTrace,decide_eq_true small,ite_true,List.append_nil]
    exact pre
  have ok := Nat.le_of_not_lt small
  have after := f.clear e ok
  let t := q.setPC (atSite b 13)
  let u := store t ((saveWords s 12).write64 (s.readReg64 .x0+8) 0) (atSite b 14)
  have p13 : Fetched (program os b) t [(atSite b 13,none,some (s.readReg64 .x0 + 8,8))] u := by
    refine retired (t := t) (stepIndex := 13) e f.safe e.running rfl (by simp [words])
      (i := .str .X64 .xzr (.Offset (.gpr 1) 8)) (by cases os <;> decide +kernel) rfl ?_
    have grant : t.mem.canWrite (t.readReg64 (.gpr 1) + 8) MemWidth.X64.bytes = true :=
      (f.safe.canWrite _ _).trans (e.writeCount ok)
    rw [evalStore _ _ _ 1 8 _ grant]
    change store _ _ (atSite b 13 + 4#64) = _
    rw [advance]; rfl
  have p14 : Fetched (program os b) u [(atSite b 14,none,none)]
      (ready b s ((saveWords s 12).write64 (s.readReg64 .x0 + 8) 0) 0) := by
    refine retired (t := u) (stepIndex := 14) e after.safe e.running rfl (by simp [words])
      (i := .moveWide .W64 .MOVZ (.gpr 0) 0 0) (by cases os <;> decide +kernel) rfl ?_
    rw [mov _ _ 0]
    change put _ _ _ (atSite b 14 + 4#64) = _
    rw [advance]
    simp [ready,u,t,q,q12,store,put,State.setPC,State.setMem,State.writeReg64,RegFile.write]
    funext i
    by_cases h : i = 0#5 <;> simp [h]
  rw [if_neg small] at pre
  rw [finalMem,if_neg small,result,if_neg small]
  refine ⟨?_,after,writtenCount _ _ _⟩
  simp only [bodyTrace,decide_eq_false small,Bool.false_eq_true,ite_false]
  exact pre.append (p13.append p14)

end Quic.ShellInit.ARM64
