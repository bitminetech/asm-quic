import Proofs.QuicFramesOutRISCV64AckSchedule
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)


theorem ackPrefixEqual {d : Invocation} (same : a.b = d.b) :
    ackPrefix a = ackPrefix d := by
  unfold ackPrefix phaseTrace startLog
  rw [same]
  rfl

theorem scheduleBound (b : Buffers) : (scheduleLog b).length ≤ 16 := by
  unfold scheduleLog clockLog
  repeat' split
  all_goals exact Nat.le_of_ble_eq_true rfl

theorem ackPrefixBound (a : Invocation) : (ackPrefix a).length ≤ 56 := by
  have beg : (startLog a).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hp : (phaseLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have hr : (rangesLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have cost := scheduleBound a.b
  unfold ackPrefix phaseTrace
  split <;> simp only [List.length_append,List.length_nil] <;> omega

end Quic.FramesOut.RISCV64
