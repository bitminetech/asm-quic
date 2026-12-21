import Proofs.QuicOnAckARM64Total

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


variable {a' : Invocation os} {x' : DetectLoss.Expected.Input} {d : Batch} {es fs : Trace}

theorem enterEqual (eq : a.b = a'.b) : enterLog a = enterLog a' := by
  unfold enterLog
  rw [eq]

theorem scanEqual {early : SentLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))))} (eq : a.b = a'.b)
    (agree : d.Agrees os.profile a.b (original a) (original a') x x') :
    scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a d.q d.k d.ranges d.hist early =
    scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a' d.q d.k d.ranges d.hist early := by
  have hist : historyLog os.profile a.b d.q d.ranges d.hist (d.updated a.b (original a)) =
      historyLog os.profile a.b d.q d.ranges d.hist (d.updated a.b (original a')) := by
    unfold historyLog
    rw [agree.records,agree.trailer,agree.base,agree.top]
  have upd (a : Invocation os) : afterLargest a d.q d.k = d.updated a.b (original a) := rfl
  have dec := agree.first
  unfold original at dec
  simp only [scansLog,beforeRecordsLog,largestLog,throughLog,spaceRoute,enterEqual eq,upd,← eq,hist,dec]

theorem Shown.equal (eq : a.b = a'.b)
    (data : d.Valid os.profile a.b (original a) x)
    (agree : d.q.count ≠ 0 → d.Agrees os.profile a.b (original a) (original a') x x')
    (left : Shown a d x es) (right : Shown a' d x' fs) : es = fs := by
  unfold Shown at left right
  by_cases zero : d.q.count = 0
  · simp only [if_pos zero] at left right
    rw [left,right,emptyLog,emptyLog,enterEqual eq,eq]
  simp only [if_neg zero] at left right
  obtain ⟨early,u,late,first,prior,post,rfl⟩ := left
  obtain ⟨early',v,late',first',prior',post',rfl⟩ := right
  have same := agree zero
  rw [← eq,← same.high] at first'
  rw [← eq] at prior'
  rw [← eq,← same.evidenceEq] at post'
  have visits := SentTrace.equal eq same.visits first first'
  have after := PostShown.equal eq ((data.2 zero).later u prior)
    (same.after u v prior prior') post post'
  rw [visits,after,scanEqual eq same]

end Quic.OnAck.ARM64
