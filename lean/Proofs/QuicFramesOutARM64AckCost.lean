import Proofs.QuicFramesOutARM64AckSchedule
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}


theorem ackPrefixEqual {d : Invocation os} (same : a.b = d.b) :
    ackPrefix a = ackPrefix d := by
  unfold ackPrefix phaseTrace startLog
  rw [same]

theorem scheduleBound (b : Buffers) : (scheduleLog b).length ≤ 16 := by
  unfold scheduleLog clockLog
  repeat' split
  all_goals exact Nat.le_of_ble_eq_true rfl

theorem ackPrefixBound (a : Invocation os) : (ackPrefix a).length ≤ 56 := by
  have beg : (startLog a).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hp : (phaseLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have hr : (rangesLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have cost := scheduleBound a.b
  unfold ackPrefix phaseTrace
  split <;> simp only [List.length_append,List.length_nil] <;> omega

end Quic.FramesOut.ARM64
