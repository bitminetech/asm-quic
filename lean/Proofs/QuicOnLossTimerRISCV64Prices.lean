import Proofs.QuicOnLossTimerRISCV64Complete
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {z : Environment a}

theorem priceAdd (x y : List (Observation CallLog)) :
    cost charge (x ++ y) = cost charge x + cost charge y := by
  simp only [cost,List.map_append,List.sum_append]

theorem priceNil : cost charge [] = 0 := rfl

theorem priceSteps (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.length_cons]
    change 1 + cost charge (es.map Observation.step) = _
    rw [ih,Nat.add_comm]

theorem priceCall (k : Callee) (es : CallLog) :
    cost charge [.nested k es] = charge es := Nat.add_zero _

theorem length_pushLog (p : Buffers) :
    (pushLog p).length = 11 := rfl
theorem length_beginLog (p : Buffers) :
    (beginLog p).length = 6 := rfl
theorem length_lossSendLog (p : Buffers) :
    (lossSendLog p).length = 5 := rfl
theorem length_lossRecvLog (p : Buffers) :
    (lossRecvLog p).length = 2 := rfl
theorem length_lossTestLog (p : Buffers) (q : Space) :
    (lossTestLog p q).length = 2 := rfl
theorem length_lossTakeLog (p : Buffers) :
    (lossTakeLog p).length = 2 := rfl
theorem length_lossBumpLog (p : Buffers) :
    (lossBumpLog p).length = 3 := rfl
theorem length_lossDecideLog (p : Buffers) :
    (lossDecideLog p).length = 2 := rfl
theorem length_detectSendLog (p : Buffers) :
    (detectSendLog p).length = 6 := rfl
theorem length_tidySendLog (p : Buffers) :
    (tidySendLog p).length = 5 := rfl
theorem length_lossSendTimerLog (p : Buffers) :
    (lossSendTimerLog p).length = 3 := rfl
theorem length_timerJoinLog (p : Buffers) :
    (timerJoinLog p).length = 1 := rfl
theorem length_exitLog (p : Buffers) :
    (exitLog p).length = 12 := rfl
theorem length_probeInitLog (p : Buffers) :
    (probeInitLog p).length = 2 := rfl
theorem length_probeSendLog (p : Buffers) :
    (probeSendLog p).length = 5 := rfl
theorem length_probeRecvLog (p : Buffers) :
    (probeRecvLog p).length = 2 := rfl
theorem length_probeStoreLog (p : Buffers) :
    (probeStoreLog p).length = 1 := rfl
theorem length_flightTestLog (p : Buffers) (q : Space) :
    (flightTestLog p q).length = 2 := rfl
theorem length_spaceTestLog (p : Buffers) :
    (spaceTestLog p).length = 2 := rfl
theorem length_confirmedTestLog (p : Buffers) :
    (confirmedTestLog p).length = 3 := rfl
theorem length_periodSendLog (p : Buffers) :
    (periodSendLog p).length = 6 := rfl
theorem length_periodOKLog (p : Buffers) :
    (periodOKLog p).length = 3 := rfl
theorem length_periodOverflowLog (p : Buffers) :
    (periodOverflowLog p).length = 2 := rfl
theorem length_addPeriodLog (p : Buffers) (q : Space) :
    (addPeriodLog p q).length = 3 := rfl
theorem length_capLog (p : Buffers) :
    (capLog p).length = 1 := rfl
theorem length_sentinelLog (p : Buffers) :
    (sentinelLog p).length = 2 := rfl
theorem length_probeTestLog (p : Buffers) :
    (probeTestLog p).length = 1 := rfl
theorem length_probeTakeLog (p : Buffers) :
    (probeTakeLog p).length = 2 := rfl
theorem length_probeBumpLog (p : Buffers) :
    (probeBumpLog p).length = 3 := rfl
theorem length_checkBestLog (p : Buffers) :
    (checkBestLog p).length = 2 := rfl
theorem length_startKeysLog (p : Buffers) :
    (startKeysLog p).length = 1 := rfl
theorem length_keysSendLog (p : Buffers) :
    (keysSendLog p).length = 5 := rfl
theorem length_keysRecvLog (p : Buffers) :
    (keysRecvLog p).length = 2 := rfl
theorem length_readKeysLog (p : Buffers) :
    (readKeysLog p).length = 1 := rfl
theorem length_hasHandshakeLog (p : Buffers) :
    (hasHandshakeLog p).length = 2 := rfl
theorem length_keysDiscardedLog (p : Buffers) :
    (keysDiscardedLog p).length = 2 := rfl
theorem length_useHandshakeLog (p : Buffers) :
    (useHandshakeLog p).length = 1 := rfl
theorem length_selectedSendLog (p : Buffers) :
    (selectedSendLog p).length = 5 := rfl
theorem length_selectedRecvLog (p : Buffers) :
    (selectedRecvLog p).length = 2 := rfl
theorem length_focusLog (p : Buffers) :
    (focusLog p).length = 1 := rfl
theorem length_setFlagLog (p : Buffers) (q : Space) :
    (setFlagLog p q).length = 3 := rfl
theorem length_appProbeLog (p : Buffers) :
    (appProbeLog p).length = 2 := rfl
theorem length_unackedSendLog (p : Buffers) :
    (unackedSendLog p).length = 7 := rfl
theorem length_rewindLog (p : Buffers) (q : Space) :
    (rewindLog p q).length = 2 := rfl
theorem length_countCheckLog (p : Buffers) :
    (countCheckLog p).length = 4 := rfl
theorem length_countStoreLog (p : Buffers) :
    (countStoreLog p).length = 2 := rfl
theorem length_probeSendTimerLog (p : Buffers) :
    (probeSendTimerLog p).length = 3 := rfl

theorem priceSpace (a : Invocation) (k : Lookup) :
    (pnTrace a k).length = 7 := by rfl

theorem price_compareLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :
    (compareLog p atTime best q).length ≤ 16 := by
  unfold compareLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_lossTestLog,length_lossTakeLog] <;> decide

theorem price_gateLog (a : Invocation) (q : Space) :
    (gateLog a q).length ≤ 16 := by
  unfold gateLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_flightTestLog,length_spaceTestLog,length_confirmedTestLog] <;> decide

theorem price_periodReceive (a : Invocation) (q : Space) :
    (periodReceive a q).length ≤ 16 := by
  unfold periodReceive
  repeat' first | split | done
  all_goals simp only [List.length_append,length_periodOKLog,length_periodOverflowLog] <;> decide

theorem price_deadlineLog (a : Invocation) (q : Space) (w : Address) :
    (deadlineLog a q w).length ≤ 16 := by
  unfold deadlineLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_addPeriodLog,length_capLog,length_sentinelLog] <;> decide

theorem price_pickProbeLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :
    (pickProbeLog p atTime best q).length ≤ 16 := by
  unfold pickProbeLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_probeTestLog,length_probeTakeLog] <;> decide

theorem price_fallbackLog (p : Buffers) (v : Address) :
    (fallbackLog p v).length ≤ 16 := by
  unfold fallbackLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_hasHandshakeLog,length_keysDiscardedLog,length_useHandshakeLog] <;> decide

theorem price_countLog (a : Invocation) :
    (countLog a).length ≤ 16 := by
  unfold countLog
  repeat' first | split | done
  all_goals simp only [List.length_append,length_countCheckLog,length_countStoreLog] <;> decide

end Quic.OnLossTimer.RISCV64
