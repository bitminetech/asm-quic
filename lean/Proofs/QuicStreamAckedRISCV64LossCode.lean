import Proofs.QuicStreamAckedLossInside
import Proofs.QuicStreamAckedRISCV64LossData
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data .linuxRV}

open Quic.StreamLoss.RVBody (Guest stable scratch saved)

theorem Retrying.platformFrame (h : Retrying a s r) (c : StreamLoss.Registered.Data .linuxRV)
    (f : stable ⟨c,s,a.physical,a.footprint⟩ t) : lossFrame a t := by
  refine ⟨?_,(fun i hi => (h.fixed.2 i hi).trans (f.2 i hi)),h.fixed.retains.trans f.retains⟩
  intro j keep other
  refine Eq.trans (h.fixed.1 j ?_) (f.1 j keep other)
  intro hit
  simp only [volatileReg,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [scratch,StreamLoss.RVBody.saved] at keep other

theorem loss_readable (e : Loaded l a) {v : Address} {n : Nat}
    (ok : StreamLoss.RVBody.canRead (lossBuffers a) v n) : canRead (buffers a) v n := by
  refine ⟨ok.1.imp id Or.inr,ok.2.1,?_⟩
  rcases ok.2.2 with ram|arg|stk
  · exact .inl (e.geometry.loss_inside a.input.slot_fit ram)
  · exact .inr (.inr (e.geometry.loss_arg arg))
  · exact .inr (.inr (e.geometry.stack_read (e.geometry.loss_below (s := lossOffset a) stk)))

theorem loss_writable (e : Loaded l a) {v : Address} {n : Nat}
    (ok : StreamLoss.RVBody.canWrite (lossBuffers a) v n) : canWrite (buffers a) v n := by
  refine ⟨.inr (.inr ok.1),ok.2.1,?_⟩
  rcases ok.2.2 with ram|stk
  · exact .inl (e.geometry.loss_inside a.input.slot_fit ram)
  · exact .inr (e.geometry.loss_below (s := lossOffset a) stk)

end Quic.StreamAcked.RISCV64
