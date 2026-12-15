import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveHandoff

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


abbrev response (a : Input) := result a.readByte (requestBytes a)

theorem tooLarge (l : Layout a) (big : a.heap.bytes < a.requestSlots) :
    needsReplacement a ∧ selection l.resources = none := by
  have := (oldBounds l).2.1
  unfold needsReplacement
  exact ⟨by omega,largeRequest l big⟩

theorem requestBound (l : Layout a) (small : a.requestSlots ≤ a.heap.bytes) :
    requestBytes a + 16 < 2^64 := by
  have size := l.resources.high
  have heap : a.heap.bytes ≤ 2^40 := by
    rw [l.resources.region]
    exact block_le_block.mpr size
  have old := (oldBounds l).2.1
  have := Nat.le_trans (retainedLength a) (historySpace l).1
  unfold requestBytes needed
  omega

theorem emptyResponse (l : Layout a) (no : selection l.resources = none) :
    response a = ⟨0,[]⟩ := by
  unfold response result
  unfold selection at no
  rw [l.resources.heap.size,no]

theorem zeroResponse (l : Layout a) :
    (response a).payload = 0 ↔ selection l.resources = none := by
  constructor
  · intro zero
    cases ok : selection l.resources with
    | none => rfl
    | some value =>
      obtain ⟨want,order,base⟩ := value
      exact False.elim ((Nat.ne_of_gt (success_fits l.resources.heap ok).1) zero)
  · intro no
    rw [emptyResponse l no]

theorem responseFits (l : Layout a) : (response a).payload < 2^64 := by
  have sz := l.admitted.1
  cases ok : selection l.resources with
  | none => rw [(zeroResponse l).mpr ok];decide
  | some value =>
    obtain ⟨want,order,base⟩ := value
    exact Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) (success_fits l.resources.heap ok).2) sz) (by decide)

theorem responseAddress (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    (response a).payload = payload (some (blockFor a base want)) := by
  rw [blockFor,l.resources.region]
  exact (Carve.current l.resources.heap ok).2.1

theorem responseOrder (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    16 ≤ (response a).payload ∧
    readLE ((response a).after a.readByte) ((response a).payload - 16) 4 = want ∧
    6 ≤ want ∧ want ≤ 40 := by
  obtain ⟨member,ptr,_⟩ := Carve.current l.resources.heap ok
  have decoded := ((Carve.allocate l.resources.heap ok).headers _ member).2.2.2.2.1
  have pick := available l.resources ok
  change (response a).payload = l.resources.heap.start + base + 16 at ptr
  rw [ptr,Nat.add_sub_cancel]
  exact ⟨Nat.le_add_left _ _,decoded,pick.1,pick.2.1⟩

theorem reserveBuffer {p : HeapAlloc.Registered.Buffers} {u : Bytes} (l : Layout a)
    (size : p.extent = a.bytes)
    (view : ∀ i < p.extent, HeapAlloc.Registered.stateBytes u p i = a.readByte i)
    (request : HeapAlloc.Registered.requestWord u p = requestBytes a)
    (separate : p.payload.toNat + 8 ≤ p.state.toNat ∨ p.state.toNat + p.extent ≤ p.payload.toNat) :
    readLE (HeapAlloc.Registered.outputBytes u p) p.payload.toNat 8 = (response a).payload ∧
    ∀ i < p.extent, HeapAlloc.Registered.stateBytes (HeapAlloc.Registered.outputBytes u p) p i =
      (response a).after a.readByte i := by
  let h : Heap a.readByte p.extent := size.symm ▸ l.resources.heap
  obtain ⟨eq,post⟩ := allocationBytes h view request separate
  refine ⟨?_,post⟩
  rw [allocationWord (by rw [eq];exact responseFits l),eq]

theorem oldBuffer {p : HeapFree.Registered.Buffers} {u : Bytes} (l : Layout a)
    (ok : selection l.resources = some (want,order,base))
    (size : p.extent = a.bytes)
    (view : ∀ i < p.extent, HeapFree.Registered.stateBytes u p i = acquired a l.cap base want i)
    (request : HeapFree.Registered.offsetWord u p = payload a.historyBlock) :
    ∃ h : Heap (HeapFree.Registered.stateBytes u p) p.extent,
      HeapFree.Registered.validOffset u p h ∧
      (∀ i < p.extent, HeapFree.Registered.stateBytes
        (HeapFree.Registered.outputBytes u p h) p i = (replacement l ok).bytes i) ∧
      h.blocks = (stagedHeap l ok).blocks ∧ h.freeList = (stagedHeap l ok).freeList ∧
      h.start = l.resources.heap.start ∧ h.top = l.resources.heap.top := by
  let h := stagedHeap l ok
  suffices all : ∀ (n : Nat) (eq : n = a.bytes),
      let source : Heap (acquired a l.cap base want) n := eq.symm ▸ h
      source.blocks = h.blocks ∧ source.freeList = h.freeList ∧
      source.start = h.start ∧ source.top = h.top ∧
      HeapFree.allocatedBlock source (payload a.historyBlock) = HeapFree.allocatedBlock h (payload a.historyBlock) ∧
      HeapFree.after source (payload a.historyBlock) = HeapFree.after h (payload a.historyBlock) by
    let source : Heap (acquired a l.cap base want) p.extent := size.symm ▸ h
    obtain ⟨blocks,lists,start,top,pick,bytes⟩ := all _ size
    refine ⟨StreamDropRx.viewHeap source view,?_,?_,blocks,lists,start,top⟩
    · unfold HeapFree.Registered.validOffset
      rw [request,StreamDropRx.view_allocated,pick]
      exact previous l ok
    · intro i hi
      exact (releaseBytes source view request i hi).trans (congrFun bytes i)
  intro n eq
  subst n
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.HistoryReserve.Registered
