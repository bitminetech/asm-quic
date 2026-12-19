import Proofs.QuicOnLossTimerARM64Deadline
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


def schedule (a : Invocation os) :=
  SetLossTimer.RFC9002.flightDeadline (timers a.b (original a)).recovery

def spaceOrNone (best : Option Space) := (best.map Space.id).getD unset

structure ProbeLeader (f : Space → Address) (s : State) (i : Address) (best : Option Space) : Prop where
  index : reg s 20 = i
  minimum : reg s 21 = low f best
  chosen : reg s 22 = spaceOrNone best

structure ProbeScan (a : Invocation os) (f : Space → Address) (s : State) (pc : Nat) (i : Address) (best : Option Space) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s i best

theorem ProbeLeader.cross (h : ProbeLeader f s i best) (same : Across s t) :
    ProbeLeader f t i best :=
  ⟨same.1.trans h.index,same.2.1.trans h.minimum,same.2.2.1.trans h.chosen⟩

def probeInitLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩]

theorem probeInitScope (e : Loaded load a) :
    Scoped os.profile a.b (probeInitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeInit (e : Loaded load a) (scan : Scan a s 160 3 none) :
    ∃ t, Runs a (probeInitLog a.b) s t ∧ ProbeScan a f t 168 0 none := by
  have c := scan.ready
  have p := c.here
  let u41 := op92800016 s
  have r40 := site40 e p
  have p41 : At a u41 164 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u42 := opd2800014 u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have run := r40.append (r41)
  have min : reg s 21 = unset := scan.lead.minimum
  exact ⟨u42,run,⟨⟨p42,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,rfl,min,rfl⟩

end Quic.OnLossTimer.ARM64
