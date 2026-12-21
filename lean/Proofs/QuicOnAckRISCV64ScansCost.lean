import Proofs.QuicOnAckRISCV64PostRun
import Proofs.QuicOnAckRISCV64Scans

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
set_option maxHeartbeats 700000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


theorem initialBound {α : Type} (weight : α → Nat) (a : Invocation) (k : SpaceID) (d : Decision) :
    cost (spaceCharge weight) (largestLog α a k d) ≤ 92 := by
  have lim := decisionBound a.b k d
  have pre : cost (spaceCharge weight) (throughLog α a k) ≤ 72 := by
    have call : cost (spaceCharge weight) (spaceRoute α a k) ≤ 10 := by
      exact of_decide_eq_true rfl
    rw [throughLog,costAppend,costAppend,costSteps,costSteps]
    simp only [enterLog,initLog,setupLog,gateLog,pickLog,List.length_append,List.length_nil,List.length_cons]
    omega
  rw [largestLog,costAppend,costSteps,List.length_append]
  simp only [compareLog,List.length_cons,List.length_nil]
  omega

theorem scansBound {hist rows : List Receipt} {es : SentLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))))}
    (seen : SentTrace (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a q rs ring rows
      (scannedHistory a q k rs hist) (largest a.b (bytes a a.initial)) 0 rows es) :
    cost charge (scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a q k rs hist es) ≤
      120 + hist.length*(29+12*rs.length) + rows.length * visitLimit a.b rs := by
  have start := initialBound ((show (Sum RecordLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) → Nat from (recordCharge (Sum.elim RecordGone.RISCV64.History.count (Sum.elim List.length (Sum.elim DetectLoss.Machine.RISCV64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))))))) a k (decision a.b q k (bytes a a.initial))
  have history := historyBound a.b q rs hist (afterLargest a q k)
  have finish := SentTrace.bound ((show (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) → Nat from (Sum.elim List.length (Sum.elim DetectLoss.Machine.RISCV64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))))) seen
  have early : cost charge (beforeRecordsLog (Sum RecordLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) a q k rs hist) ≤
      92 + (14 + hist.length*(29+12*rs.length)) := by
    unfold beforeRecordsLog
    rw [costAppend,costSteps]
    exact Nat.add_le_add start history
  unfold scansLog
  rw [costAppend,costAppend,costSteps]
  refine Nat.le_trans (Nat.add_le_add early (Nat.add_le_add (Nat.le_refl _) finish)) ?_
  simp only [retireInitLog,List.length_cons,List.length_nil]
  omega

end Quic.OnAck.RISCV64
