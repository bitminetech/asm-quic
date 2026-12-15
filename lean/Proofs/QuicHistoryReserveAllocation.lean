import Expected.QuicHistoryReserveResources
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}

theorem bytesEq (a : Input) : requestedExtent a = requestBytes a + headerBytes := by
  change 16 + requestBytes a = requestBytes a + 16
  omega

theorem available (r : Resources a) (ok : selection r = some (want,order,base)) :
    AvailableOrder a want := by
  obtain ⟨req,le,hi,_⟩ := selection_bounds ok
  obtain ⟨minimum,_,space,first⟩ := request_some req
  have ch := Carve.choose (h := r.heap) ok
  have hit : base ∈ r.heap.freeList order := by rw [ch.head];simp
  obtain ⟨x,mem,eq⟩ := (r.free order).mpr ⟨_,hit⟩
  have upper := r.high
  refine ⟨minimum,by omega,by rw [bytesEq];exact space,?_,x,mem,by omega⟩
  by_cases eq : want = 6
  · exact .inl eq
  right
  unfold minimumOrder at minimum
  rw [bytesEq]
  exact first _ (show 6 ≤ want - 1 by omega) (by omega)

theorem exhausted (r : Resources a) (none : selection r = none) : ¬ ∃ k, AvailableOrder a k := by
  rintro ⟨k,lo,hi,room,minimal,x,free,le⟩
  rw [bytesEq] at room minimal
  have req : requestedOrder (requestBytes a) = some k := by
    apply requestedOrder_eq lo (by omega) room
    intro j hj smaller
    rcases minimal with eq|lt
    · unfold minimumOrder at hj;omega
    · exact Nat.lt_of_le_of_lt (block_le_block.mpr (show j ≤ k-1 by omega)) lt
  obtain ⟨p,hp⟩ := (r.free x.1).mp ⟨x,free,rfl⟩
  have hi' : x.1 ≤ r.heap.top := (r.heap.headers _ ((r.heap.listed x.1).2.2 _ hp)).2.1
  have empty := selection_none_heads req r.heap.maximum none _ le hi'
  have eq := Carve.list_zero r.heap (Nat.lt_of_le_of_lt hi' r.heap.maximum) empty
  rw [eq] at hp;cases hp

theorem allocation (r : Resources a) (ok : selection r = some (want,order,base)) :
    AllocationResult a.bytes a.heap.bytes (requestedExtent a - 16) a.heap
      (a.sentBlock :: a.historyBlock.toList) (blockExtent r.heap.start (Carve.lower base want)) want := by
  have pick := Carve.choose (h := r.heap) ok
  have upper := r.high
  have inside : base+blockBytes order ≤ blockBytes r.heap.top :=
    (r.heap.headers _ pick.found).2.2.2.1
  have smaller := block_le_block.mpr pick.le
  have room := (available r ok).2.2.1
  have maxOrder := Nat.le_trans pick.le (Nat.le_trans pick.hi upper)
  rw [r.region]
  refine ⟨⟨_,r.low,upper,rfl⟩,rfl,r.heap.containsHeap.2,pick.lo,maxOrder,rfl,
    Nat.le_add_right _ _,?_,?_,?_⟩
  · simp only [Extent.Fits,blockExtent,Carve.lower];omega
  · have large : 16 ≤ requestedExtent a := Nat.le_add_right _ _
    change requestedExtent a - 16 + 16 ≤ 2^want
    omega
  · intro x hx
    obtain ⟨b,hb,live,rfl⟩ := r.owned x hx
    have sep := Carve.separate r.heap pick.found hb (by intro eq;rw [← eq] at live;cases live)
    simp only [Carve.Apart,Carve.source] at sep
    simp only [Extent.Disjoint,blockExtent,Carve.lower];omega

end Quic.HistoryReserve.Registered
