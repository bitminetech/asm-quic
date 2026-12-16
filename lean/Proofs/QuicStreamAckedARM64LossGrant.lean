import Proofs.QuicStreamAckedARM64LossCode
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

theorem Retrying.grants (h : Retrying a s r) (e : Loaded l a)
    (recov : Recovery d (buffers a) (lossOffset a)) (ins : InsertEnv a d) (env : LossEnv a d) :
    StreamLoss.ARM64.Permission (lossBuffers a) s.mem := by
  have g := e.geometry
  have base : StreamLoss.ARM64.frame (lossBuffers a) = (lossBuffers a).stack os.profile := by
    cases os <;> rfl
  refine ⟨h.bodyImage recov env,h.childImage e ins,?_,?_,?_,?_,?_⟩
  · intro v n hv
    rw [h.writes.readable]
    exact e.readable v n (.inl (g.loss_inside a.input.slot_fit hv))
  · intro v n hv
    rw [h.writes.writeable]
    exact e.writable v n (.inl (g.loss_inside a.input.slot_fit hv))
  · intro v n hv
    rw [h.writes.readable]
    exact e.readable v n (.inr (.inr (g.loss_arg hv)))
  · intro v n hv
    rw [base] at hv
    rw [h.writes.readable]
    exact e.readable v n (.inr (.inr (g.stack_read (g.loss_below hv))))
  · intro v n hv
    rw [base] at hv
    rw [h.writes.writeable]
    exact e.writable v n (.inr (g.loss_below hv))

end Quic.StreamAcked.ARM64
