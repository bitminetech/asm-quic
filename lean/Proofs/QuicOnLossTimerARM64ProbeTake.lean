import Proofs.QuicOnLossTimerARM64ProbeTest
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
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 300, 4, []⟩,
   ⟨p.entry + 304, 4, []⟩]

theorem probeTakeScope (e : Loaded load a) :
    Scoped os.profile a.b (probeTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTake (e : Loaded load a) (c : Ready a s 300)
    (idx : reg s 20 = q.id) (tmp : reg s 9 = f q) :
    ∃ t, Runs a (probeTakeLog a.b) s t ∧ ProbeScan a f t 308 q.id (some q) := by
  have p := c.here
  let u76 := opaa0903f5 s
  have r75 := site75 e p
  have p76 : At a u76 304 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u77 := opaa1403f6 u76
  have r76 := site76 e p76
  have p77 : At a u77 308 := by
    refine ⟨?_,p76.live,p76.frame⟩
    change u76.pc + 4 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have run := r75.append (r76)
  refine ⟨u77,?_,⟨⟨⟨p77,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,idx,tmp,?_⟩⟩
  · exact run
  · exact idx

def pickProbeLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then probeTestLog p
  else probeTestLog p ++ probeTakeLog p

theorem compareProbe (e : Loaded load a)
    (c : Ready a s 292) (h : ProbeLeader f s q.id best)
    (val : reg s 9 = f q) :
    ∃ t, Runs a (pickProbeLog a.b f best q) s t ∧
      Scoped os.profile a.b (pickProbeLog a.b f best q) ∧
      ProbeScan a f t 308 q.id (consider f best q) := by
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

end Quic.OnLossTimer.ARM64
