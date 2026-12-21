import Proofs.QuicFrameAckARM64EcnCall
import Proofs.QuicFrameAckARM64EcnSites

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def ecnCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+536,4,[]⟩]

theorem ecnCheckScope (e : Loaded l a) : Scoped os.profile a.b (ecnCheck a.b) := by
  exact Scoped.cons (e.geometry.observed (d := 536) (by rw [size os];decide) (by decide) noAccess) .empty

theorem checkEcn (e : Loaded l a) {s : Arm64.State} {q : Input} {status savedIndex : Address}
    (act : Active a q s 536)
    (code : some (reg s 0) = some status)
    (idx : reg s 26 = savedIndex) :
    ∃ t, Path engine os.profile a.b (ecnCheck a.b) s t ∧
      Active a q t (if status = 0 then 540 else 616) ∧
      bytes t.mem = bytes s.mem ∧ reg t 26 = savedIndex := by
  have v := Option.some.inj code
  have path := at_inst536 e act.frame act.live act.pc
  unfold inst536 at path
  rw [v] at path
  by_cases zero : status = 0
  · rw [if_pos zero] at path ⊢
    let t := {s with pc := s.pc+4}
    have pc : t.pc = a.b.entry+540 := by
      change s.pc+4 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,
      act.live,act.vectors,act.platform⟩,rfl,idx⟩
  · rw [if_neg zero] at path ⊢
    let t := {s with pc := s.pc+80}
    have pc : t.pc = a.b.entry+616 := by
      change s.pc+80 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,
      act.live,act.vectors,act.platform⟩,rfl,idx⟩

end Quic.FrameAck.ARM64
