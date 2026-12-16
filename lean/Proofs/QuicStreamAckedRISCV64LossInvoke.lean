import Proofs.QuicStreamAckedLossFrame
import Proofs.QuicStreamAckedRISCV64LossCall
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

variable {call : StreamLoss.RVBody.Call} {es : List RetryEvent}

def lossLog (k : Public) (r : Interval) (es : List RetryEvent) : Prop :=
  ∃ child, StreamLoss.Registered.Nested (StreamLoss.RVBody.model).child (k.loss .linuxRV r) child ∧
    es = StreamLoss.RVBody.trace (k.loss .linuxRV r) child

theorem lossLog.unique {k : Public} {fs : List RetryEvent}
    (x : lossLog k r es) (y : lossLog k r fs) : es = fs := by
  obtain ⟨i,hi,rfl⟩ := x
  obtain ⟨j,hj,rfl⟩ := y
  have eq := StreamLoss.Registered.Nested.unique (StreamLoss.RVBody.childEqual) hi hj
  rw [eq]

theorem Retrying.invoke (h : Retrying a s r) (e : Loaded l a)
    (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) (out : Advanced a.input (arena a s))
    (omitted : (phase (bytes a a.initial) (buffers a)).2 = some r) :
    ∃ call es t, LossRun a recov s call es t ∧ lossLog (publicKey a.input) r es ∧
      LossData a.input recov (bytes a s) r call.g.d ∧
      View (buffers a) (arena a t) (retry (arena a s) (lossOffset a) (some r)) := by
  obtain ⟨c,info⟩ := h.data e recov env out omitted
  obtain ⟨call,entry,physical,footprint,eq⟩ := h.enter e env info
  have total : StreamLoss.Registered.Total (StreamLoss.RVBody.model) := lossEqual.progressAssumptions
  obtain ⟨t,es,w⟩ := total call
  have key : call.g.d.key = (publicKey a.input).loss .linuxRV r := by
    rw [eq_of_heq eq] <;> exact info.key
  have trace : lossLog (publicKey a.input) r es := by
    rw [lossLog,← key]
    exact w.trace
  refine ⟨call,es,t,⟨entry,physical,footprint,?_,?_,?_,?_,w⟩,trace,?_,?_⟩
  · rw [eq_of_heq eq] <;> exact info.layout
  · rw [eq_of_heq eq] <;> exact info.site
  · rw [eq_of_heq eq] <;> exact heq_of_eq info.load
  · rw [eq_of_heq eq] <;> exact heq_of_eq info.nested
  · rw [eq_of_heq eq];exact info
  · apply info.view e.geometry
    have give : ∀ i, call.g.d.outside i → mappedBytesView call.g.physical t i = call.g.d.output i :=
      w.result.bytes
    rw [physical,eq_of_heq eq] at give
    exact give

end Quic.StreamAcked.RISCV64
