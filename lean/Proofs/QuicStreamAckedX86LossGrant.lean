import Proofs.QuicStreamAckedX86LossCode
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

theorem Retrying.canonical (h : Retrying a s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : LossEnv a d) :
    let b := lossBuffers a
    ∀ reg ∈ [b.ram,b.input,StreamLoss.X86_64.stack b,b.entryText os.profile (lossSite os.profile),
      b.code os.profile,b.callee os.profile], ∀ v, reg.Contains v → X86.canonical v = true := by
  have g := e.geometry
  have bound := bound_calls e d
  have base : StreamLoss.X86_64.stack (lossBuffers a) = (lossBuffers a).stack os.profile := by
    cases os <;> rfl
  have target : (lossBuffers a).callee os.profile = insertCode (d.load (addSite false)) := by
    unfold insertCode
    rw [bound.dest]
    cases os <;> rfl
  have window := (bound.loss_window (lossOffset a) (wrapper_bytes e h.writes)).2.1
  dsimp only
  rw [base,target]
  intro z hz v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (e.writable v (.inl (g.loss_ram a.input.slot_fit hv))).2
  · exact (e.writable v (.inr (g.loss_local hv))).2
  · exact (e.writable v (.inr (g.loss_stack_in hv))).2
  · exact (e.codeExecutable _ (window v hv)).2
  · exact (env.executable v hv).2
  · exact (ins.executable false v hv).2

end Quic.StreamAcked.X86_64
