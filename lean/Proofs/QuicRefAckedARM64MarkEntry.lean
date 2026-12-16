import Proofs.QuicRefAckedARM64MarkCode
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l}

theorem MarkStart.admit (h : MarkStart a s) (e : Loaded l a) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    StreamResetAcked.ARM64.LoadedEntry (markOS os) (markLoad (d.load .reset)) s := by
  let p := buffers a
  have g := e.geometry
  have b := bound_calls e d
  have flags : s.readReg64 (.gpr 0) = flagsPtr p (answer a) := h.flags
  have call : (markLoad (d.load .reset)).actualCall = p.entry + 132 := by
    have eq := b.call .reset
    cases os <;> exact eq
  have loaded : HasImage p.entry s.mem := by
    apply keep_image h.writes
    · simpa only [p,buffers,e.caller] using e.wrapperImage
    intro i lt
    exact g.protect_code (address_inside _ g.codeValid (by change i < (p.code os.profile).size; rw [code_size];exact lt))
  refine ⟨⟨?_,h.running,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,mark_site d,mark_window e d,?_,?_,h.apart e d f⟩
  · rw [mark_entry]; exact h.child z
  · rw [mark_entry,destination b];exact h.pc
  · rw [flags];exact f.aligned
  · have al := g.frame_align (initial_align e)
    rw [frame_base] at al
    rw [h.sp];exact al
  · rw [flags];exact f.valid g
  · rw [mark_entry];exact z.valid
  · rw [flags];exact h.stack.readable _ _ (e.readable _ _ (.inl f.area))
  · rw [flags,h.stack.writeable];exact e.writable _ _ (.inl f.area)
  · rw [flags,mark_entry]
    intro i hi j hj eq
    have hit := offset_in g.stateValid f.area hi
    rw [eq] at hit
    exact z.state _ hit (address_inside _ z.valid hj)
  · rw [mark_link,continuation_eq b];exact h.link
  · rw [call];exact (loaded ⟨33,by decide⟩).2.1
  · rw [call,BitVec.add_assoc];exact (loaded ⟨34,by decide⟩).2.1

end Quic.RefAcked.ARM64
