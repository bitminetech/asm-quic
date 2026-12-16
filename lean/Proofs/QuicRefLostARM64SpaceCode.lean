import Proofs.QuicRefLostARM64SpaceStart
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l}


theorem SpaceStart.index (h : SpaceStart a s) (e : Loaded l a) :
    Space.ARM64.input s = (req a).space := by
  unfold Space.ARM64.input
  rw [show Space.ARM64.inputPtr s = _ from h.arg]
  exact input_read e.geometry h.stack 16 (by decide)

theorem SpaceStart.linked (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall os.profile (d.load .space) s.mem.read8
      (fun v n => s.mem.canExec v n = true) ((buffers a).arg os.profile) := by
  have im : readsImage s.mem.read8 (buffers a).entry (image os.profile) := by
    let p := buffers a
    intro i hi
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
    exact z.wrapper i hi
  apply (bound_calls e d).space_linked e.geometry im
  rw [h.stack.executable]
  cases os <;> exact z.window

theorem SpaceStart.child (h : SpaceStart a s) (z : SpaceEnv a d) :
    Space.ARM64.HasImage (d.load .space).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(h.stack.executable _ _).trans executable,?_⟩
  rw [← fetched,h.stack.read32]
  intro j hj hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 7 := i.isLt
  exact z.stack _ (stack_in hit) (address_inside _ z.valid (by change 4*i.val+j < 28; omega))

end Quic.RefLost.ARM64
