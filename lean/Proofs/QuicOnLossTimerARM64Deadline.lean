import Proofs.QuicOnLossTimerARM64AddPeriod
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.SetLossTimer (deadline latest)
variable {v w : Address}

def sentinelLog (p : Buffers) : List Event :=
  [⟨p.entry + 280, 4, []⟩,
   ⟨p.entry + 284, 4, []⟩]

theorem sentinelScope (e : Loaded load a) :
    Scoped os.profile a.b (sentinelLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def capLog (p : Buffers) : List Event :=
  [⟨p.entry + 288, 4, []⟩]

theorem capScope (e : Loaded load a) :
    Scoped os.profile a.b (capLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 288) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentinel (e : Loaded load a) (c : Ready a s 280)
    (val : reg s 9 = v) :
    ∃ z, Runs a (sentinelLog a.b) s z ∧
      SumState a (if v ≠ unset then 292 else 288) v s z := by
  have p := c.here
  let u71 := opb100053f s
  have r70 := site70 e p
  have p71 : At a u71 284 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r70
  have cond : ConditionHolds .NE u71.pstate = decide (v ≠ unset) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 9) 1 false).2 = _
    rw [neAfterAdd,val]
  have r := site71 e p71
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ unset then 292 else 288)
  let z := {u71 with pc := dest}
  have jump : op54000041 u71 = z := by
    unfold op54000041 z dest
    rw [cond,p71.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,val⟩
  have path := run.append r
  exact path

theorem cap (e : Loaded load a) (c : Ready a s 288) :
    ∃ z, Runs a (capLog a.b) s z ∧ SumState a 292 latest s z := by
  have p := c.here
  let u73 := op92800029 s
  have r72 := site72 e p
  have p73 : At a u73 292 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r72
  exact ⟨u73,run,⟨⟨p73,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

def deadlineLog (a : Invocation os) (q : Space) (w : Address) :=
  if 2^64 ≤ (sentAt a q).toNat + w.toNat then addPeriodLog a.b q ++ capLog a.b
  else if sentAt a q+w ≠ unset then addPeriodLog a.b q ++ sentinelLog a.b
  else (addPeriodLog a.b q ++ sentinelLog a.b) ++ capLog a.b

theorem finishDeadline (e : Loaded load a) (c : Ready a s 268)
    (dur : reg s 0 = w) (src : reg s 23 = spaceBase a.b.connection q) :
    ∃ z, Runs a (deadlineLog a q w) s z ∧ Scoped os.profile a.b (deadlineLog a q w) ∧
      SumState a 292 (deadline (sentAt a q) w.toNat) s z := by
  obtain ⟨u,first,sum⟩ := addPeriod (q := q) e c dur src
  have one := addPeriodScope e q
  have two := sentinelScope e
  have three := capScope e
  rw [← deadlineCarry,deadlineLog]
  by_cases high : 2^64 ≤ (sentAt a q).toNat + w.toNat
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

end Quic.OnLossTimer.ARM64
