import Proofs.QuicOnAckX86PostRun
import Proofs.QuicOnAckX86Scans

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 700000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


theorem initialBound {α : Type} (weight : α → Nat) (a : Invocation os) (k : SpaceID) (d : Decision) :
    cost (spaceCharge weight) (largestLog α a k d) ≤ 92 := by
  have lim := decisionBound os.profile a.b k d
  have pre : cost (spaceCharge weight) (throughLog α a k) ≤ 72 := by
    have call : cost (spaceCharge weight) (spaceRoute α a k) ≤ 10 := by
      cases os <;> exact of_decide_eq_true rfl
    rw [throughLog,costAppend,costAppend,costSteps,costSteps]
    simp only [enterLog,initLog,setupLog,gateLog,pickLog,List.length_append,List.length_nil,List.length_cons]
    omega
  rw [largestLog,costAppend,costSteps,List.length_append]
  simp only [compareLog,List.length_cons,List.length_nil]
  omega

theorem scansBound {hist rows : List Receipt} {es : SentLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))))}
    (seen : SentTrace (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a q rs ring rows
      (scannedHistory a q k rs hist) (largest a.b (bytes a.initial.mem)) 0 rows es) :
    cost charge (scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a q k rs hist es) ≤
      120 + hist.length*(29+12*rs.length) + rows.length * visitLimit a.b rs := by
  have start := initialBound ((show (Sum RecordLog (Sum RecordGone.X86_64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) → Nat from (recordCharge (Sum.elim RecordGone.X86_64.History.count (Sum.elim List.length (Sum.elim DetectLoss.Machine.X86_64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))))))) a k (decision a.b q k (bytes a.initial.mem))
  have history := historyBound os.profile a.b q rs hist (afterLargest a q k)
  have finish := SentTrace.bound ((show (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) → Nat from (Sum.elim List.length (Sum.elim DetectLoss.Machine.X86_64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent)))))))) seen
  have early : cost charge (beforeRecordsLog (Sum RecordLog (Sum RecordGone.X86_64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))))) a q k rs hist) ≤
      92 + (14 + hist.length*(29+12*rs.length)) := by
    unfold beforeRecordsLog
    rw [costAppend,costSteps]
    exact Nat.add_le_add start history
  unfold scansLog
  rw [costAppend,costAppend,costSteps]
  refine Nat.le_trans (Nat.add_le_add early (Nat.add_le_add (Nat.le_refl _) finish)) ?_
  simp only [retireInitLog,List.length_cons,List.length_nil]
  omega

end Quic.OnAck.X86_64
