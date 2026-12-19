import Proofs.QuicOnLossTimerRISCV64AddPeriod
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.SetLossTimer (deadline latest)
variable {v w : Address}

def sentinelLog (p : Buffers) : List Event :=
  [⟨p.entry + 202, 2, []⟩,
   ⟨p.entry + 204, 4, []⟩]

theorem sentinelScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sentinelLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def capLog (p : Buffers) : List Event :=
  [⟨p.entry + 208, 4, []⟩]

theorem capScope (e : Loaded load a) :
    Scoped .linuxRV a.b (capLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentinel (e : Loaded load a) (c : Ready a s 202)
    (val : HasWord s 5 (v)) :
    ∃ z, Runs a (sentinelLog a.b) s z ∧
      SumState a (if v ≠ unset then 210 else 208) v s z := by
  have p78 := c.here
  rw [e.caller] at p78
  obtain ⟨r78,p79⟩ := one_addi e p78 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u79 := regStep load.actualEntry 202 s 6 (-1)
  change At (a := a) load u79 204 at p79
  have rhs : HasWord u79 6 unset := word_set (validReg _ (by decide)) _
  have br := one_branch e p79 (by decide) (target := 210) (lhs := 5) (rhs := 6)
    .ne (6) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((val).regKeep (by decide)) (rhs) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r78.append (br.1)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if v ≠ unset then jumpStep load.actualEntry 204 u79 (address load.actualEntry 210)
    else skipStep load.actualEntry 204 u79,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,?_,
    (by split;exact ((val).regKeep (by decide)).jump;exact ((val).regKeep (by decide)).skip)⟩
  · unfold sentinelLog
    rw [e.entry];exact path
  · split <;> unfold Across u79
    all_goals simp [jumpStep,skipStep,stage,regStep,xreg,read_put_other]

theorem cap (e : Loaded load a) (c : Ready a s 208) :
    ∃ z, Runs a (capLog a.b) s z ∧ SumState a 210 latest s z := by
  have p80 := c.here
  rw [e.caller] at p80
  obtain ⟨r80,p81⟩ := one_addi e p80 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-2) rfl
  let u81 := regStep load.actualEntry 208 s 5 (-2)
  change At (a := a) load u81 210 at p81
  refine ⟨u81,?_,⟨⟨(by rw [e.caller];exact p81),(c.sp).regKeep (by decide),
      c.bank,c.framed.mem p81.frame rfl⟩,
    c.view,(c.state).regKeep (by decide),(c.conn).regKeep (by decide)⟩,?_,word_set (validReg _ (by decide)) _⟩
  · unfold capLog
    simp only [observe,e.width] at r80
    rw [e.entry];exact r80
  · unfold Across u81
    simp [stage,regStep,xreg,read_put_other]

def deadlineLog (a : Invocation) (q : Space) (w : Address) :=
  if (sentAt a q+w).toNat < w.toNat then addPeriodLog a.b q ++ capLog a.b
  else if sentAt a q+w ≠ unset then addPeriodLog a.b q ++ sentinelLog a.b
  else (addPeriodLog a.b q ++ sentinelLog a.b) ++ capLog a.b

theorem finishDeadline (e : Loaded load a) (c : Ready a s 192)
    (dur : HasWord s 10 (w)) (src : HasWord s 21 (spaceBase a.b.connection q)) :
    ∃ z, Runs a (deadlineLog a q w) s z ∧ Scoped .linuxRV a.b (deadlineLog a q w) ∧
      SumState a 210 (deadline (sentAt a q) w.toNat) s z := by
  obtain ⟨u,first,sum⟩ := addPeriod (q := q) e c dur src
  have one := addPeriodScope e q
  have two := sentinelScope e
  have three := capScope e
  rw [← deadlineSum,deadlineLog]
  by_cases high : (sentAt a q+w).toNat < w.toNat
  · rw [if_pos high] at sum
    rw [if_pos high,if_pos (Or.inl high)]
    obtain ⟨z,run,top⟩ := cap e sum.ready
    exact ⟨z,first.append run,one.append three,top.ready,sum.keeps.trans top.keeps,top.value⟩
  rw [if_neg high] at sum
  rw [if_neg high]
  obtain ⟨v,second,check⟩ := sentinel e sum.ready sum.value
  by_cases valid : sentAt a q+w ≠ unset
  · rw [if_pos valid] at check
    rw [if_pos valid,if_neg (not_or.mpr ⟨high,valid⟩)]
    exact ⟨v,first.append second,one.append two,check.ready,sum.keeps.trans check.keeps,check.value⟩
  · rw [if_neg valid] at check
    rw [if_neg valid,if_pos (Or.inr (Classical.byContradiction valid))]
    obtain ⟨z,run,top⟩ := cap e check.ready
    exact ⟨z,(first.append second).append run,(one.append two).append three,
      top.ready,(sum.keeps.trans check.keeps).trans top.keeps,top.value⟩

end Quic.OnLossTimer.RISCV64
