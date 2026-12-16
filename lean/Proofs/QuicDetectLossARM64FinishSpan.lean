import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CompareSpan
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def finishSpanTrace (p : Buffers) (st : SpanSweep) :=
  spanDiffTrace p ++ (compareSpanTrace p ++ writeBestTrace p)

theorem finishSpan_run (e : Loaded l a) {st result : SpanSweep}
    (h : Tracking a s i item 488 (rows,some st))
    (first : reg s 9 = earliestW (some st)) (time : reg s 11 = lastW (some st))
    (lo : result.earliest = st.earliest) (hi : result.last = st.last)
    (best : wordMaximum (widthW st) (bestW (some st)) = bestW (some result)) :
    ∃ t, Steps (buffers a).entry (finishSpanTrace (buffers a) st) s t ∧
      Tracking a t i item 508 (rows,some result) := by
  obtain ⟨u,sub,hu,diff⟩ := spanDiff_run e h first time
  obtain ⟨v,test,hv,value⟩ := compareSpan_run e hu diff
  unfold finishSpanTrace
  rw [best] at value
  obtain ⟨t,save,ht⟩ := writeBest_run e hv lo hi value
  exact ⟨t,sub.append (test.append save),ht⟩

end Quic.DetectLoss.Machine.ARM64
