import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveRoute

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


theorem chargeAppend (x y : List Part) : charge (x++y) = charge x + charge y := by
  simp [charge,List.sum_append]

theorem chargeSeries (f : Nat → Part) (n : Nat) (cost : ∀ i, (f i).limit = 32) :
    charge (series f 0 n) = 32*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : series f 0 (n+1) = series f 0 n ++ [f n] := by simp [series,List.range'_concat]
    rw [eq,chargeAppend,ih,Nat.mul_succ]
    simp [charge,cost]

theorem searchBound (g : Geometry) :
    charge g.search ≤ 32*g.ring.length + 32*g.times.length + 64 := by
  have h := (throughRing g.ring).1
  unfold Geometry.search
  dsimp only
  rw [chargeAppend,chargeSeries _ _ (fun _ => rfl)]
  split
  · change _ + 32 ≤ _
    omega
  · rename_i t _
    have bound := (throughTimes t g.times).1
    rw [chargeAppend,chargeAppend,chargeSeries _ _ (fun _ => rfl)]
    split <;> change _ + (32 + _ + 32) ≤ _ <;> omega

theorem transferBound (g : Geometry) (d : Nat) :
    charge (g.transfer d) ≤ 32*g.times.length + 128 := by
  have bound : g.count ≤ g.times.length := by unfold Geometry.count;split <;> omega
  rw [Geometry.transfer,chargeAppend,chargeAppend]
  split
  · change 32 + 0 + 32 ≤ _
    omega
  · rw [chargeAppend,chargeAppend,chargeSeries _ _ (fun _ => rfl)]
    change 32 + (32 + _ + 32) + 32 ≤ _
    omega

theorem roomBound (k : Public) :
    charge k.room ≤ 32*k.g.times.length + 4096 := by
  unfold Public.room
  split
  · rw [chargeAppend]
    have := transferBound k.g k.g.old
    change _ + 32 ≤ _
    omega
  · rw [chargeAppend]
    split
    · change 1472 + 32 ≤ _
      omega
    · rename_i want order base _
      rw [chargeAppend]
      have := transferBound k.g (k.g.heap.start+base+16)
      change 1472 + (_ + 2472) ≤ _
      omega

theorem pathBound (k : Public) :
    charge k.path ≤ 4352 + 32*k.g.ring.length + 64*k.g.times.length := by
  have search := searchBound k.g
  have room := roomBound k
  unfold Public.path
  dsimp only
  rw [chargeAppend]
  split
  · change 32 + 32 ≤ _
    omega
  rw [chargeAppend]
  split
  · change 32 + (32 + 32) ≤ _
    omega
  rw [chargeAppend]
  split
  · change 32 + (32 + (32 + 32)) ≤ _
    omega
  rw [chargeAppend,chargeAppend,chargeAppend]
  change 32 + (32 + (32 + (32 + _ + 32 + _))) ≤ _
  omega

end Quic.HistoryReserve.Registered
