import Proofs.QuicOnLossTimerARM64LossTest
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

def lossTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, []⟩]

theorem lossTakeScope (e : Loaded load a) :
    Scoped os.profile a.b (lossTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTake (e : Loaded load a) (c : Ready a s 80)
    (idx : reg s 20 = q.id) (tmp : reg s 9 = times a q) :
    ∃ t, Runs a (lossTakeLog a.b) s t ∧ Scan a t 88 q.id (some q) := by
  have p := c.here
  let u21 := opaa0903f5 s
  have r20 := site20 e p
  have p21 : At a u21 84 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u22 := opaa1403f6 u21
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,p21.live,p21.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have run := r20.append (r21)
  refine ⟨u22,?_,⟨⟨⟨p22,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,idx,tmp,?_⟩⟩
  · exact run
  · intro q' eq
    cases eq
    exact idx

def compareLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then lossTestLog p q
  else lossTestLog p q ++ lossTakeLog p

theorem compareLoss {u : State} (e : Loaded load a)
    (hit : Found a q.id 68 u s) (h : Leader a s q.id best) :
    ∃ t, Runs a (compareLog a.b (times a) best q) s t ∧
      Scoped os.profile a.b (compareLog a.b (times a) best q) ∧
      Scan a t 88 q.id (consider (times a) best q) := by
  obtain ⟨v,run,scan,tmp⟩ := lossTest e hit h
  unfold compareLog consider
  by_cases take : (low (times a) best).toNat ≤ (times a q).toNat
  · rw [if_pos take] at scan ⊢
    unfold low at take
    rw [if_neg (Nat.not_lt.mpr take)]
    exact ⟨v,run,lossTestScope e q,scan⟩
  · rw [if_neg take] at scan ⊢
    unfold low at take
    rw [if_pos (Nat.lt_of_not_ge take)]
    obtain ⟨t,step,sel⟩ := lossTake e scan.ready scan.lead.index tmp
    exact ⟨t,run.append step,(lossTestScope e q).append (lossTakeScope e),sel⟩

end Quic.OnLossTimer.ARM64
