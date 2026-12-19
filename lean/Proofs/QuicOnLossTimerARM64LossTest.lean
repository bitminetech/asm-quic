import Proofs.QuicOnLossTimerARM64Compare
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

def lossTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 68, 4, [(.read, spaceBase p.connection q + 56,8)]⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩]

theorem lossTestScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (lossTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 56,8) from (h.loss g q).scope))) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTest {u : State} (e : Loaded load a)
    (hit : Found a q.id 68 u s) (h : Leader a s q.id best) :
    ∃ z, Runs a (lossTestLog a.b q) s z ∧
      Scan a z (if (low (times a) best).toNat ≤ (times a q).toNat then 88 else 80) q.id best ∧
      reg z 9 = times a q := by
  have c := hit.ready
  have w := c.view.loss e.geometry q
  have p := c.here
  have value : s.mem.read64 (reg s 0+56) = times a q := by
    rw [hit.base,read_word _ _ w.fit];exact w.value
  let u18 := opf9401c09 s
  have r17 := site17 e p (by rw [hit.base];exact p.frame.read e _ _ w.scope)
  have p18 : At a u18 72 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u19 := opeb15013f u18
  have r18 := site18 e p18
  have p19 : At a u19 76 := by
    refine ⟨?_,p18.live,p18.frame⟩
    change u18.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  have run := r17.append (r18)
  have cond : ConditionHolds .CS u19.pstate = decide ((low (times a) best).toNat ≤ (times a q).toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (s.mem.read64 (reg s 0+56)) (~~~(reg s 21)) true).2 = _
    rw [unsignedGE,value,h.minimum]
  have r := site19 e p19
  let dest := a.b.entry + BitVec.ofNat 64 (if (low (times a) best).toNat ≤ (times a q).toNat then 88 else 80)
  let z := {u19 with pc := dest}
  have jump : op54000062 u19 = z := by
    unfold op54000062 z dest
    rw [cond,p19.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩,value⟩
  have path := run.append r
  simp only [observe,hit.base,List.cons_append,List.nil_append] at path
  exact path

end Quic.OnLossTimer.ARM64
