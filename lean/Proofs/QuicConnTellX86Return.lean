import Proofs.QuicConnTellX86Setup
import Proofs.QuicConnTellX86EndSites

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

def zeroLog (b : Buffers) : List Event :=
  [⟨b.entry+669,2,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped os.profile a.b (zeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 669)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem completeReturn (e : Loaded l a) (c : Children Cpu)
    (act : Active a s 669)
    (bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)) :
    ∃ t, Route engine os.profile a.b c
        ((zeroLog a.b).map Observation.step ++ (restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ bytes t.mem = bytes s.mem := by
  let u0 := s
  have p0 : u0.rip = a.b.entry+669 := act.pc
  have r0 := at_inst669 (s := u0) e act.frame act.live p0
  let u1 := inst669 u0
  change Path engine os.profile a.b [⟨u0.rip,2,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+671 := by
    change u0.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have ready : Ready a u1 := ⟨act.frame,act.live,p1,act.sp,act.ambient,bank⟩
  obtain ⟨t,run,rest,result,mem⟩ := epilogue e ready c (status := 0) rfl
  exact ⟨t,.append (.block r0 (zeroScope e)) run,rest,result,congrArg bytes mem⟩

end Quic.ConnTell.X86_64
