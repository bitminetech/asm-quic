import Proofs.QuicDetectLossARM64SpaceCert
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

theorem SpaceStart.admit (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.ARM64.Entry (spaceOS os) (spaceLoad (d.load .space)) s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have arg : Space.ARM64.inputPtr s = p.arg os.profile := h.arg
  have out : Space.ARM64.outputPtr s = p.output os.profile := h.out
  refine ⟨h.running,?_,?_,?_,?_,?_,h.arg_align e,h.stack_align e,?_,?_,?_,?_,?_,?_,h.outCode e z,h.site e z⟩
  · rw [space_entry];exact h.child z
  · rw [space_entry,destination bound];exact h.pc
  · rw [h.index e];exact h.valid
  · rw [space_link,continuation_eq bound];exact h.link
  · rw [arg];exact g.arg_align (initial_align e)
  · rw [arg];exact g.arg_valid
  · rw [out];exact g.output_valid
  · rw [space_entry];exact z.valid
  · rw [arg];exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr (g.stack_read g.arg_word))))
  · rw [out,h.writes.writeable];exact e.writable _ _ (.inr g.output_area)
  · rw [out,arg];exact g.distinct

end Quic.DetectLoss.Machine.ARM64
