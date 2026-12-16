import Proofs.QuicHandshakeCompleteX86DiscardArgs
import Proofs.QuicDiscardSpaceX86Memory

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

theorem DiscardArgs.loaded (h : DiscardArgs a s) (e : Loaded l a)
    (z : DiscardCode a d) (i : ActualInput a d s) :
    DiscardSpace.Machine.X86_64.Loaded (d.load .discard) (discardCall a d s i) := by
  have bd := bound_calls e d
  have g := e.geometry
  have align : (buffers a).sp.toNat % 16 = os.profile.stack := by
    cases os <;> exact e.stackAligned
  have b := g.borrow d
  have layout : DiscardSpace.Machine.X86_64.buffers (discardCall a d s i) = (discardBuffers (buffers a) d) := h.layout e d
  have sp : s.regs.rsp.toNat % 16 = 8 := by
    change (actual a d s).sp.toNat % 16 = _
    rw [h.layout e d]
    have al := g.child_align align
    rw [show os.profile.stack = 8 by cases os <;> rfl] at al
    exact al
  have image : readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
    apply h.writes.image
    · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
      simpa only [buffers,e.caller] using e.wrapperImage
    intro i hi
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)
  have apart (v : Address) (code : ((discardBuffers (buffers a) d).code os.profile).Contains v) :
      ¬ mutable os.profile (buffers a) v := by
    rintro (data | stack)
    · exact z.text.state _ data code
    exact z.text.stack _ (stack_in stack) code
  refine ⟨rfl,h.pc_eq e d,h.running,?_,?_,?_,?_,sp,
    (congrArg Prod.fst h.fixed.1).trans e.directionClear,?_,?_,?_,?_⟩
  · rw [layout]
    exact bd.discard_binding g image
  · rw [layout];rfl
  · apply h.writes.image z.child
    intro j hj
    apply apart
    apply address_inside _ z.text.valid
    cases os <;> exact hj
  · rw [layout]
    exact bd.discard_geometry g align z.text
  · rw [layout];exact z.executable
  · exact (e.codeExecutable _ (bd.within .discard)).2
  · rw [layout]
    rintro v (data | arg | stack)
    · exact e.readable _ (.inl data)
    · exact e.readable _ (.inr (.inr (stack_in (b.input_in arg))))
    · exact e.readable _ (.inr (.inr (stack_in (b.stack_in stack))))
  · rw [layout]
    rintro v (data | stack)
    · exact e.writable _ (.inl data)
    · exact e.writable _ (.inr (b.write_in stack).1)

end Quic.HandshakeComplete.Machine.X86_64
