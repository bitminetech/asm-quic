import Proofs.QuicHandshakeCompleteARM64DiscardArgs
import Proofs.QuicDiscardSpaceARM64Memory

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

theorem DiscardArgs.loaded (h : DiscardArgs a s) (e : Loaded l a)
    (z : DiscardCode a d) (i : ActualInput a d s) :
    DiscardSpace.Machine.ARM64.Loaded (d.load .discard) (discardCall a d s i) := by
  have bd := bound_calls e d
  have g := e.geometry
  have align : (buffers a).sp.toNat % 16 = os.profile.stack := by
    cases os <;> exact e.stackAligned
  have b := g.borrow d
  have layout : DiscardSpace.Machine.ARM64.buffers (discardCall a d s i) = (discardBuffers (buffers a) d) := h.layout e d
  have sp : s.sp.toNat % 16 = 0 := by
    change (actual a d s).sp.toNat % 16 = _
    rw [h.layout e d]
    have al := g.child_align align
    rw [show os.profile.stack = 0 by cases os <;> rfl] at al
    exact al
  have image : readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
    intro j hj
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hj))]
    exact z.wrapper j hj
  have apart (v : Address) (code : ((discardBuffers (buffers a) d).code os.profile).Contains v) :
      ¬ mutable os.profile (buffers a) v := by
    rintro (data | stack)
    · exact z.text.state _ data code
    exact z.text.stack _ (stack_in stack) code
  refine ⟨rfl,h.pc_eq e d,h.running,?_,h.link.trans (continuation_eq bd .discard).symm,
    ?_,?_,sp,?_,?_⟩
  · rw [layout]
    exact bd.discard_binding g image
  · apply DiscardSpace.Machine.ARM64.keep_image h.writes z.child
    intro j hj
    apply apart
    apply address_inside _ z.text.valid
    cases os <;> exact hj
  · rw [layout]
    exact bd.discard_geometry g align z.text
  · rw [layout]
    intro v n hit
    change s.mem.canRead v n = true
    rw [h.writes.readable]
    exact e.readable _ _ (hit.imp_right fun h => .inr (g.stack_read (b.read_area h)))
  · rw [layout]
    intro v n hit
    change s.mem.canWrite v n = true
    rw [h.writes.writeable]
    exact e.writable _ _ (hit.imp_right b.write_area)

end Quic.HandshakeComplete.Machine.ARM64
