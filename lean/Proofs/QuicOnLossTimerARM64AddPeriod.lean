import Proofs.QuicOnLossTimerARM64PeriodWalk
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


theorem addValue (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

theorem addCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a b false).2 = decide (2^64 ≤ a.toNat + b.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = b.toNat + a.toNat := by
    simp only [sum,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide,sumNat,Nat.add_comm b.toNat a.toNat]

theorem neAfterAdd (a : Address) :
    ConditionHolds .NE (AddWithCarry64 a 1 false).2 = decide (a ≠ unset) := by
  change (!((AddWithCarry64 a 1 false).1 == 0#64)) = _
  rw [addValue]
  apply Bool.eq_iff_iff.mpr
  simp [unset]
  bv_omega

def sentAt (a : Invocation os) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).lastSent

structure SumState (a : Invocation os) (pc : Nat) (v : Address) (s t : State) : Prop where
  ready : Ready a t pc
  keeps : Across s t
  value : reg t 9 = v

def addPeriodLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 268, 4, [(.read, spaceBase p.connection q + 64,8)]⟩,
   ⟨p.entry + 272, 4, []⟩,
   ⟨p.entry + 276, 4, []⟩]

theorem addPeriodScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (addPeriodLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 64,8) from (h.field g q (off := 64) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem addPeriod (e : Loaded load a) (c : Ready a s 268)
    (dur : reg s 0 = w)
    (src : reg s 23 = spaceBase a.b.connection q) :
    ∃ z, Runs a (addPeriodLog a.b q) s z ∧
      SumState a (if 2^64 ≤ (sentAt a q).toNat + w.toNat then 288 else 280) (sentAt a q+w) s z := by
  have f := c.view.field e.geometry q (off := 64) (by decide) (by decide)
  have p := c.here
  have read : s.mem.read64 (reg s 23+64) = sentAt a q := by
    rw [src,read_word _ (spaceBase a.b.connection q + 64) f.fit];exact f.value
  let u68 := opf94022e9 s
  have r67 := site67 e p (by rw [src];exact p.frame.read e _ _ f.scope)
  have p68 : At a u68 272 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u69 := opab000129 u68
  have r68 := site68 e p68
  have p69 : At a u69 276 := by
    refine ⟨?_,p68.live,p68.frame⟩
    change u68.pc + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have run := r67.append (r68)
  have value : reg u69 9 = sentAt a q+w := by
    change (AddWithCarry64 (s.mem.read64 (reg s 23+64)) (reg s 0) false).1 = _
    rw [addValue,read,dur]
  have cond : ConditionHolds .CS u69.pstate = decide (2^64 ≤ (sentAt a q).toNat + w.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (s.mem.read64 (reg s 23+64)) (reg s 0) false).2 = _
    rw [addCarry,read,dur]
  have r := site69 e p69
  let dest := a.b.entry + BitVec.ofNat 64 (if 2^64 ≤ (sentAt a q).toNat + w.toNat then 288 else 280)
  let z := {u69 with pc := dest}
  have jump : op54000062 u69 = z := by
    unfold op54000062 z dest
    rw [cond,p69.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,value⟩
  have path := run.append r
  simp only [observe,src,List.cons_append,List.nil_append] at path
  exact path

end Quic.OnLossTimer.ARM64
