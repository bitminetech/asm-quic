import Proofs.QuicStreamAckedLossFrame
import Proofs.QuicStreamAckedARM64LossCall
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

variable {call : StreamLoss.ARM64.Call (platform os)} {es : List RetryEvent}

def lossLog (k : Public) (os : OS) (r : Interval) (es : List RetryEvent) : Prop :=
  ∃ child, StreamLoss.Registered.Nested (StreamLoss.ARM64.model (platform os)).child (k.loss os.profile r) child ∧
    es = StreamLoss.ARM64.trace (k.loss os.profile r) child

theorem lossLog.unique {k : Public} {fs : List RetryEvent}
    (x : lossLog k os r es) (y : lossLog k os r fs) : es = fs := by
  obtain ⟨i,hi,rfl⟩ := x
  obtain ⟨j,hj,rfl⟩ := y
  have eq := StreamLoss.Registered.Nested.unique (StreamLoss.ARM64.childEqual (platform os)) hi hj
  rw [eq]

theorem Retrying.invoke (h : Retrying a s r) (e : Loaded l a)
    (recov : Recovery d (buffers a) (lossOffset a))
    (ins : InsertEnv a d) (env : LossEnv a d) (out : Advanced a.input (arena a s))
    (omitted : (phase (bytes a.initial.mem) (buffers a)).2 = some r) :
    ∃ call es t, LossRun a recov s call es t ∧ lossLog (publicKey a.input) os r es ∧
      View (buffers a) (arena a t) (retry (arena a s) (lossOffset a) (some r)) := by
  obtain ⟨c,info⟩ := h.data e recov ins env out omitted
  obtain ⟨call,entry,eq⟩ := h.enter e ins env info
  have total : StreamLoss.Registered.Total (StreamLoss.ARM64.model (platform os)) := (lossEqual os).progressAssumptions
  obtain ⟨t,es,w⟩ := total call
  have key : call.d.key = (publicKey a.input).loss os.profile r := by
    cases os <;> rw [eq_of_heq eq] <;> exact info.key
  have trace : lossLog (publicKey a.input) os r es := by
    rw [lossLog,← key]
    exact w.trace
  refine ⟨call,es,t,⟨entry,?_,?_,?_,?_,w⟩,trace,?_⟩
  · cases os <;> rw [eq_of_heq eq] <;> exact info.layout
  · cases os <;> rw [eq_of_heq eq] <;> exact info.site
  · cases os <;> rw [eq_of_heq eq] <;> exact heq_of_eq info.load
  · cases os <;> rw [eq_of_heq eq] <;> exact heq_of_eq info.nested
  · apply info.view e.geometry
    cases os <;> rw [← eq_of_heq eq] <;> exact w.result.bytes

end Quic.StreamAcked.ARM64
