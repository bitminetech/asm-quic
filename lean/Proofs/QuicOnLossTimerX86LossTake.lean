import Proofs.QuicOnLossTimerX86LossTest
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def lossTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 67, 3, []⟩,
   ⟨p.entry + 70, 3, []⟩]

theorem lossTakeScope (e : Loaded load a) :
    Scoped os.profile a.b (lossTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 67) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 70) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTake (e : Loaded load a) (c : Ready a s 67)
    (idx : s.regs.rbp = q.id) (tmp : s.regs.rcx = times a q) :
    ∃ t, Runs a (lossTakeLog a.b) s t ∧ Scan a t 73 q.id (some q) := by
  have p := c.here
  let u22 := op4989cc s
  have r21 := site21 e p
  have p22 : At a u22 70 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u23 := op4989ed u22
  have r22 := site22 e p22
  have p23 : At a u23 73 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change u22.rip + 3 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have run := r21.append (r22)
  simp only [observe,p.pc,p22.pc,List.cons_append,List.nil_append] at run
  refine ⟨u23,?_,⟨⟨⟨p23,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,idx,tmp,?_⟩⟩
  · exact run
  · intro q' eq
    cases eq
    exact idx

def compareLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then lossTestLog p q
  else lossTestLog p q ++ lossTakeLog p

theorem compareLoss {u : Cpu} (e : Loaded load a)
    (hit : Found a q.id 58 u s) (h : Leader a s q.id best) :
    ∃ t, Runs a (compareLog a.b (times a) best q) s t ∧
      Scoped os.profile a.b (compareLog a.b (times a) best q) ∧
      Scan a t 73 q.id (consider (times a) best q) := by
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

end Quic.OnLossTimer.X86_64
