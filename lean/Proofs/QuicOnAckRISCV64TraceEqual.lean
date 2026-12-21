import Proofs.QuicOnAckRISCV64Total

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


variable {a' : Invocation} {x' : DetectLoss.Expected.Input} {d : Batch} {es fs : Trace}

theorem enterEqual (eq : a.b = a'.b) : enterLog a = enterLog a' := by
  unfold enterLog
  rw [eq];rfl

theorem scanEqual {early : SentLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))))} (eq : a.b = a'.b)
    (agree : d.Agrees .linuxRV a.b (original a) (original a') x x') :
    scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a d.q d.k d.ranges d.hist early =
    scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a' d.q d.k d.ranges d.hist early := by
  have hist : historyLog a.b d.q d.ranges d.hist (d.updated a.b (original a)) =
      historyLog a.b d.q d.ranges d.hist (d.updated a.b (original a')) := by
    unfold historyLog
    rw [agree.records,agree.trailer,agree.base,agree.top]
  have upd (a : Invocation) : afterLargest a d.q d.k = d.updated a.b (original a) := rfl
  have dec := agree.first
  unfold original at dec
  simp only [scansLog,beforeRecordsLog,largestLog,throughLog,spaceRoute,enterEqual eq,upd,← eq,hist,dec]

theorem Shown.equal (eq : a.b = a'.b)
    (data : d.Valid .linuxRV a.b (original a) x)
    (agree : d.q.count ≠ 0 → d.Agrees .linuxRV a.b (original a) (original a') x x')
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

end Quic.OnAck.RISCV64
