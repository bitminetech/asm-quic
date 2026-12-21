import Proofs.QuicConnTellARM64Setup
import Proofs.QuicConnTellARM64EndSites

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Arm64.State}

def zeroLog (b : Buffers) : List Event :=
  [⟨b.entry+636,4,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped os.profile a.b (zeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 636)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem completeReturn (e : Loaded l a) (c : Children Arm64.State)
    (act : Active a s 636)
    (bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)) :
    ∃ t, Route engine os.profile a.b c
        ((zeroLog a.b).map Observation.step ++ (restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ bytes t.mem = bytes s.mem := by
  let u0 := s
  have p0 : u0.pc = a.b.entry+636 := act.pc
  have r0 := at_inst636 (s := u0) e act.frame act.live p0
  let u1 := inst636 u0
  change Path engine os.profile a.b [⟨a.b.entry+636,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+640 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ready : Ready a u1 := ⟨act.frame,act.live,p1,act.sp,⟨act.vectors,act.platform⟩,bank⟩
  obtain ⟨t,run,rest,result,mem⟩ := epilogue e ready c (status := 0) rfl
  exact ⟨t,.append (.block r0 (zeroScope e)) run,rest,result,congrArg bytes mem⟩

end Quic.ConnTell.ARM64
