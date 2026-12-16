import Proofs.QuicRefLostX86Accept
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {z : LossLink d}


theorem StreamStart.canonical_child (h : StreamStart a s) (e : Loaded l a) (y : StreamEnv a z)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let c := streamBuffers z (buffers a) (answer a)
    ∀ r ∈ [c.ram,c.input,StreamLoss.X86_64.stack c,c.entryText os.profile (streamSite os.profile),
      c.code os.profile,c.callee os.profile], ∀ v, r.Contains v → canonical v = true := by
  let c := streamBuffers z (buffers a) (answer a)
  have g := e.geometry
  intro b r hr v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (e.readable _ (.inl ((h.transfer e kind live).slot_contains g hv))).2
  · exact (e.writable _ (.inr (g.arg_stack hv))).2
  · have eq : StreamLoss.X86_64.stack b = b.stack os.profile := by cases os <;> rfl
    rw [eq] at hv
    exact (e.writable _ (.inr (g.child_stack (z := z) (off := answer a) hv))).2
  · exact (e.codeExecutable _ (((bound_calls e d).streamSetup z (answer a)).2.2 v hv)).2
  · exact (y.executable (streamText d) List.mem_cons_self v hv).2
  · exact (y.executable (rangeText z) (by simp) v hv).2

end Quic.RefLost.X86_64
