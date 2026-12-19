import Proofs.QuicOnLossTimerARM64ProbeBump
import Proofs.QuicOnLossTimerARM64ProbeLookup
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

variable {f : Space → Address}

structure Gate (a : Invocation os) (f : Space → Address) (q : Space) (best : Option Space)
    (pc : Nat) (s : State) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s q.id best
  saved : reg s 23 = spaceBase a.b.connection q

def probeStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]

theorem probeStoreScope (e : Loaded load a) :
    Scoped os.profile a.b (probeStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeStore {u : State} (e : Loaded load a) (hit : Found a q.id 196 u s)
    (h : ProbeLeader f s q.id best) :
    ∃ z, Runs a (probeStoreLog a.b) s z ∧ Gate a f q best 200 z := by
  have c := hit.ready
  have p := c.here
  let u50 := opaa0003f7 s
  have r49 := site49 e p
  have p50 : At a u50 200 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r49
  exact ⟨u50,run,⟨⟨p50,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨h.index,h.minimum,h.chosen⟩,hit.base⟩

end Quic.OnLossTimer.ARM64
