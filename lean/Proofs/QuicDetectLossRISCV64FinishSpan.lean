import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CompareSpan
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def finishSpanTrace (p : Buffers) (st : SpanSweep) :=
  spanDiffTrace p ++ (compareSpanTrace p ++ if (widthW st).toNat ≤ (bestW (some st)).toNat then [] else writeBestTrace p)

theorem finishSpan_run (e : Loaded l a) {st result : SpanSweep}
    (h : Tracking a s i item 412 (rows,some st))
    (first : HasWord s 5 (earliestW (some st))) (time : HasWord s 7 (lastW (some st)))
    (lo : result.earliest = st.earliest) (hi : result.last = st.last)
    (best : wordMaximum (widthW st) (bestW (some st)) = bestW (some result)) :
    ∃ t, Steps (buffers a).entry (finishSpanTrace (buffers a) st) s t ∧
      Tracking a t i item 424 (rows,some result) := by
  obtain ⟨u,sub,hu,diff⟩ := spanDiff_run e h first time
  obtain ⟨v,test,hv,value⟩ := compareSpan_run e hu diff
  unfold finishSpanTrace
  unfold wordMaximum at best
  by_cases keep : (widthW st).toNat ≤ (bestW (some st)).toNat
  · rw [if_pos keep] at hv
    rw [if_neg (Nat.not_lt.mpr keep)] at best
    rw [if_pos keep,List.append_nil]
    exact ⟨v,sub.append test,⟨hv.toControl,hv.pc,hv.atSlot,hv.progress,
    hv.base,
    hv.index,
    hv.connPtr,
    hv.scratch,
    hv.ptr,
    hv.number,
    hv.delay,
    hv.cutoff,
    hv.latest,
    hv.cursor,
    hv.first.trans (congrArg (BitVec.ofNat 64) lo.symm),
    hv.last.trans (congrArg (BitVec.ofNat 64) hi.symm),
    hv.span.trans best,
    hv.history,
    hv.remaining,
    hv.record⟩⟩
  rw [if_neg keep] at hv ⊢
  rw [if_pos (Nat.lt_of_not_ge keep)] at best
  rw [best] at value
  obtain ⟨t,save,ht⟩ := writeBest_run e hv lo hi value
  exact ⟨t,sub.append (test.append save),ht⟩

end Quic.DetectLoss.Machine.RISCV64
