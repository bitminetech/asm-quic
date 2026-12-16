import Proofs.QuicRefLostARM64SpaceCert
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

theorem SpaceStart.admit (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.ARM64.Entry (spaceOS os) (spaceLoad (d.load .space)) s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have arg : Space.ARM64.inputPtr s = p.request + 16 := h.arg
  have out : Space.ARM64.outputPtr s = p.arg os.profile := h.out
  refine ⟨h.running,?_,?_,?_,?_,?_,h.arg_align e,h.stack_align e,?_,?_,?_,?_,?_,?_,h.outCode e z,h.site e z⟩
  · rw [space_entry];exact h.child z
  · rw [space_entry,destination bound];exact h.pc
  · rw [h.index e];exact a.input.space
  · rw [space_link,continuation_eq bound];exact h.link
  · rw [arg];exact g.lastAligned
  · rw [arg];exact g.lastWord
  · rw [out];exact g.output_valid
  · rw [space_entry];exact z.valid
  · rw [arg];exact h.stack.readable _ _ (e.readable _ _ (.inr (.inl g.lastScope)))
  · rw [out,h.stack.writeable];exact e.writable _ _ (.inr g.output_area)
  · rw [out,arg];exact g.outLast

end Quic.RefLost.ARM64
