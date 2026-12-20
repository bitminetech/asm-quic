import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ExitAt

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

theorem smallExit (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 480) :
    ∃ t, Route engine os.profile a.b c ((smallLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 1 ∧
      t.mem = s.mem := by
  let u := inst480 s
  have r0 := at_inst480 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+484 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst484 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (smallLog a.b) s (inst484 u) := by
    exact r0.append r1
  have target : u.pc+8 = a.b.entry+492 := by rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst484,target] at path
  exact ⟨_,.block path (smallScope e),⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

theorem invalidExit (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 488) :
    ∃ t, Route engine os.profile a.b c ((invalidLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 2 ∧
      t.mem = s.mem := by
  let u := inst488 s
  have r0 := at_inst488 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+492 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (invalidLog a.b) s u := by
    exact r0
  exact ⟨_,.block path (invalidScope e),⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.StreamFrame.ARM64
