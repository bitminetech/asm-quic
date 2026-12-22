import Expected.QuicHistoryReserveLinked
import Expected.QuicOnLossTimerSentRing
import Expected.QuicOnLossTimerTimer
import Expected.QuicPTOPeriodUncappedBaseline
import Expected.QuicSpaceContract
import Expected.QuicStreamFreeView

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.SetLossTimer.RFC9002 (readSlots)
variable {mem : Bytes} {v : Address}

def publicSlots : List Nat :=
  [400,832,408,896,1328,904,1392,1824,1400,8,16,72,2272,2280,2096,2296,2352,2360,856]

theorem public_slot_bounds {i : Nat} (h : i ∈ publicSlots) : i+8 ≤ 2520 ∧ i%8=0 :=
  (show ∀ j ∈ publicSlots, j+8 ≤ 2520 ∧ j%8=0 by decide +kernel) i h

theorem timer_slots (conn : Address) :
    readSlots conn = publicSlots.map (fun i => conn + BitVec.ofNat 64 i) := by
  simp only [readSlots,SetLossTimer.connectionReadSlots,SetLossTimer.spaceBase,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,BitVec.add_assoc]
  rfl

theorem timer_slot {conn : Address} (h : v ∈ readSlots conn) :
    ∃ i, i + 8 ≤ 2520 ∧ i % 8 = 0 ∧ v = conn + BitVec.ofNat 64 i := by
  rw [timer_slots] at h
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨i,(public_slot_bounds mem).1,(public_slot_bounds mem).2,rfl⟩

end Quic.OnLossTimer.Registered
