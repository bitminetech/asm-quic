import Proofs.QuicRefAckedX86Grants
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}

theorem StreamStart.loaded (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) {off : Nat}
    (im : StreamImages a s (streamArgs a d s) off eng) :
    StreamAcked.X86_64.Loaded (d.load .stream) (streamInvoke a d s i) := by
  let p := buffers a
  have g := e.geometry
  have b := bound_calls e d
  have eq : StreamAcked.X86_64.buffers (streamInvoke a d s i) = streamBuffers d p := h.args e d
  have geo := g.stream b env.code (initial_align e)
  have al := g.child_align (initial_align e)
  refine ⟨rfl,?_,h.running,?_,?_,im.body,?_,?_,?_,im.executable,?_,?_,?_⟩
  · rw [destination b];exact h.pc
  · rw [eq];exact h.linked e
  · rw [eq];rfl
  · rw [eq];exact geo
  · change s.regs.rsp.toNat % 16 = 8
    rw [h.sp,← child_sp _ os]
    cases os <;> exact al
  · exact (congrArg Prod.fst h.fixed.1).trans e.directionClear
  · exact (e.codeExecutable _ (b.within .stream)).2
  · rw [eq]
    intro v area
    apply e.readable
    rcases area with data|arg|st
    · exact .inl data
    · exact .inr (.inr (g.arg_stack arg))
    · exact .inr (.inr (g.child_stack st))
  · rw [eq]
    intro v area
    apply e.writable
    rcases area with data|st
    · exact .inl data
    · exact .inr (g.child_write (d := d) (v := v) (n := 1) st)

end Quic.RefAcked.X86_64
