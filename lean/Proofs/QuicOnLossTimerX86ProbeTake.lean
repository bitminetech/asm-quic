import Proofs.QuicOnLossTimerX86ProbeTest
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
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 303, 3, []⟩,
   ⟨p.entry + 306, 3, []⟩]

theorem probeTakeScope (e : Loaded load a) :
    Scoped os.profile a.b (probeTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 303) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 306) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTake (e : Loaded load a) (c : Ready a s 303)
    (idx : s.regs.rbp = q.id) (tmp : s.regs.rax = f q) :
    ∃ t, Runs a (probeTakeLog a.b) s t ∧ ProbeScan a f t 309 q.id (some q) := by
  have p := c.here
  let u79 := op4989c4 s
  have r78 := site78 e p
  have p79 : At a u79 306 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u80 := op4989ed u79
  have r79 := site79 e p79
  have p80 : At a u80 309 := by
    refine ⟨?_,p79.live,p79.frame⟩
    change u79.rip + 3 = _
    rw [p79.pc,BitVec.add_assoc]
    rfl
  have run := r78.append (r79)
  simp only [observe,p.pc,p79.pc,List.cons_append,List.nil_append] at run
  refine ⟨u80,?_,⟨⟨⟨p80,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,idx,tmp,?_⟩⟩
  · exact run
  · exact idx

def pickProbeLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then probeTestLog p
  else probeTestLog p ++ probeTakeLog p

theorem compareProbe (e : Loaded load a)
    (c : Ready a s 298) (h : ProbeLeader f s q.id best)
    (val : s.regs.rax = f q) :
    ∃ t, Runs a (pickProbeLog a.b f best q) s t ∧
      Scoped os.profile a.b (pickProbeLog a.b f best q) ∧
      ProbeScan a f t 309 q.id (consider f best q) := by
  obtain ⟨v,run,scan,tmp⟩ := probeTest (f := f) (q := q) e c h val
  unfold pickProbeLog consider
  by_cases take : (low f best).toNat ≤ (f q).toNat
  · rw [if_pos take] at scan ⊢
    unfold low at take
    rw [if_neg (Nat.not_lt.mpr take)]
    exact ⟨v,run,probeTestScope e,scan⟩
  · rw [if_neg take] at scan ⊢
    unfold low at take
    rw [if_pos (Nat.lt_of_not_ge take)]
    obtain ⟨t,step,sel⟩ := probeTake (f := f) (q := q) e scan.ready scan.lead.index tmp
    exact ⟨t,run.append step,(probeTestScope e).append (probeTakeScope e),sel⟩

end Quic.OnLossTimer.X86_64
