import Proofs.QuicOnAckARM64Setup
import Proofs.QuicOnAckARM64RestoreFrame
import Proofs.QuicOnAckARM64TimerSites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

structure Ending (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + 836
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+836,4,[]⟩,
   ⟨b.entry+840,4,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 840)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def endLog (os : OS) (b : Buffers) := successLog b ++ restoreLog os.profile b

theorem finish (e : Loaded l a) (h : Ending a s) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((endLog os a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Framed a t ∧ bytes t.mem = bytes s.mem := by
  let v := inst836 s
  let u := inst840 v
  have pc : v.pc = a.b.entry + 840 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (successLog a.b) s u :=
    (at_inst836 e h.frame h.live h.pc).append (at_inst840 (s := v) e h.frame h.live pc)
  have pc' : u.pc = a.b.entry + 844 := by
    change v.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have ready : Ready a u := ⟨h.frame,h.live,pc',congrArg (· + 48) h.sp,h.ambient,h.bank⟩
  have status : reg u 0 = 0 := rfl
  obtain ⟨t,route,done,zero,same⟩ := epilogue e ready c status
  unfold endLog
  rw [List.map_append]
  exact ⟨t,.append (.block path (successScope e)) route,done,zero,
    by unfold Framed;rw [same];exact ready.frame,by rw [same];rfl⟩

end Quic.OnAck.ARM64
