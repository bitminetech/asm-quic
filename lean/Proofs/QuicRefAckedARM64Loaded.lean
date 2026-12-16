import Proofs.QuicRefAckedARM64Grants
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
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}

theorem StreamStart.loaded (h : StreamStart a s) (e : Loaded l a) (z : FindEnv a d)
    (env : StreamEnv a d links) {off : Nat}
    (im : StreamImages a s (streamArgs a d s) off eng) :
    StreamAcked.ARM64.Loaded (d.load .stream) (streamInvoke a d s i) := by
  let p := buffers a
  have g := e.geometry
  have b := bound_calls e d
  have eq : StreamAcked.ARM64.buffers (streamInvoke a d s i) = streamBuffers d p := h.args e d
  have geo := g.stream b env.code (initial_align e)
  have al := g.child_align (initial_align e)
  refine ⟨rfl,?_,h.running,?_,?_,im.body,?_,?_,?_,?_⟩
  · rw [destination b];exact h.pc
  · rw [eq];exact h.linked e z
  · change reg s 30 = continuation (d.load .stream)
    rw [continuation_eq b];exact h.link
  · rw [eq];exact geo
  · change s.sp.toNat % 16 = 0
    rw [h.sp,← child_sp _ os]
    cases os <;> exact al
  · rw [eq]
    intro v n area
    apply h.stack.readable
    apply e.readable
    rcases area with data|arg|st
    · exact .inl data
    · exact .inr (.inr (g.stack_read (g.arg_read arg)))
    · exact .inr (.inr (g.stack_read (g.child_read st)))
  · rw [eq]
    intro v n area
    change s.mem.canWrite v n = true
    rw [h.stack.writeable]
    exact e.writable _ _ (area.imp_right (fun st => g.child_write st))

end Quic.RefAcked.ARM64
