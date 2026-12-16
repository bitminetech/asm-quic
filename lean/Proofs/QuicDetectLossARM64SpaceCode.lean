import Proofs.QuicDetectLossSpaceLink
import Expected.QuicDetectLossARM64SpaceRaw
import Proofs.QuicDetectLossARM64SpaceStart
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

variable {d : Children l}

theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by
  cases os <;> exact e.stackAligned

theorem SpaceStart.index (h : SpaceStart a s) (e : Loaded l a) :
    Space.ARM64.input s = space a := by
  unfold Space.ARM64.input
  rw [show Space.ARM64.inputPtr s = _ from h.arg]
  rw [local_arg];exact h.indexWord

theorem SpaceStart.linked (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall os.profile (d.load .space) s.mem.read8
      (fun v n => s.mem.canExec v n = true) ((buffers a).output os.profile) := by
  have im : readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
    let p := buffers a
    intro i hi
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
    exact z.wrapper i hi
  apply (bound_calls e d).space_linked e.geometry im
  rw [h.writes.executable]
  cases os <;> exact z.window

theorem SpaceStart.child (h : SpaceStart a s) (z : SpaceEnv a d) :
    Space.ARM64.HasImage (d.load .space).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 7 := i.isLt
  have there := address_inside _ z.valid (show 4*i.val+j < 28 by omega)
  rcases hit with hit|hit
  · exact z.state _ hit there
  exact z.stack _ (stack_in hit) there

end Quic.DetectLoss.Machine.ARM64
