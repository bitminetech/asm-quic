import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveDecode

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


def ApartTrailer (a : Input) (cap : Nat) (out : Option Extent) :=
  payload out + 24*(retained a).length ≤ descriptor a cap ∨
  descriptor a cap + 24 ≤ payload out

theorem oldBounds (l : Layout a) :
    payload a.historyBlock + 24*a.history.capacity ≤ a.bytes ∧
    24*a.history.capacity ≤ a.heap.bytes ∧
    ApartTrailer a l.cap a.historyBlock := by
  obtain ⟨_,_,heap,_,_,_,_,_,_,_,_,_,block,_⟩ := l.admitted
  have tr := l.trailer
  have len := Nat.le_trans (retainedLength a) (historySpace l).1
  unfold ApartTrailer descriptor
  cases old : a.historyBlock <;> rw [old] at block
  · change a.history.capacity = 0 at block
    change 0 + _ ≤ _ ∧ _ ∧ (0 + _ ≤ _ ∨ _ ≤ 0)
    omega
  · rename_i x
    obtain ⟨lo,hi,sep,_,fit⟩ := block
    unfold Extent.Fits at heap hi
    unfold Extent.Disjoint at sep
    change x.start+16 + _ ≤ _ ∧ _ ∧ (x.start+16 + _ ≤ _ ∨ _ ≤ x.start+16)
    omega

theorem newBounds (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    payload (some (blockFor a base want)) + 24*payloadCapacity want ≤ a.bytes ∧
    ApartTrailer a l.cap (some (blockFor a base want)) ∧
    payload (some (blockFor a base want)) ≠ payload a.historyBlock := by
  have al := allocation l.resources ok
  rw [show blockExtent l.resources.heap.start (Carve.lower base want) = blockFor a base want by
    unfold blockFor;rw [l.resources.region];rfl] at al
  obtain ⟨_,_,heap,_,_,eq,_,hi,_,fresh⟩ := al
  have apart := fresh a.sentBlock List.mem_cons_self
  have tr := l.trailer
  have len := selectedCapacity _ ok
  let x := blockFor a base want
  have fit : 16 + 24*payloadCapacity want ≤ x.bytes := by
    have space := (available l.resources ok).2.2.1
    have enough : 16 ≤ requestedExtent a := Nat.le_add_right _ _
    unfold payloadCapacity x
    omega
  unfold Extent.Fits at heap hi
  unfold Extent.Disjoint at apart
  unfold ApartTrailer descriptor
  change x.start+16+_ ≤ _ ∧ (x.start+16+_ ≤ _ ∨ _ ≤ x.start+16) ∧
    x.start+16 ≠ payload a.historyBlock
  unfold x at *
  refine ⟨by omega,by omega,?_⟩
  cases old : a.historyBlock with
  | none => change _ ≠ 0;omega
  | some y =>
    have sep := fresh y (by simp [old])
    have b := (historySpace l).2
    rw [old] at b
    have : 16 + a.history.capacity*24 ≤ y.bytes := b.2
    unfold Extent.Disjoint at sep
    change _ ≠ y.start + 16
    omega

theorem countBound (l : Layout a) : (retained a).length < 2^64 := by
  have := l.admitted.1
  have := (oldBounds l).1
  have := Nat.le_trans (retainedLength a) (historySpace l).1
  omega

theorem compactedDecodes (l : Layout a) :
    Encodes (stage a l.cap a.readByte a.historyBlock a.history.capacity)
      (descriptor a l.cap) a.historyBlock ⟨a.history.capacity,retained a⟩ := by
  obtain ⟨fits,_,apart⟩ := oldBounds l
  have := l.admitted.1
  exact stageEncodes l (by omega) (by omega) (countBound l) apart

theorem acquiredDecodes (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    Encodes (acquired a l.cap base want) (descriptor a l.cap)
      (some (blockFor a base want)) ⟨payloadCapacity want,retained a⟩ := by
  obtain ⟨fits,apart,_⟩ := newBounds l ok
  have := l.admitted.1
  exact stageEncodes l (by omega) (by omega) (countBound l) apart

end Quic.HistoryReserve.Registered
