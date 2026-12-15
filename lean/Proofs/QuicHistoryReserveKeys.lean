import Expected.QuicHistoryReservePublic
import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveScan

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


variable {b : Buffers}
attribute [local irreducible] readLE orders requestedOrder

theorem publicRequest (l : Layout a) : (publicKey b l).bytes = requestBytes a := by
  change 24*(a.requestSlots+(geometry l).count) = _
  rw [(scanCount l).1]
  rfl

theorem publicSelection (l : Layout a) : (publicKey b l).pick = selection l.resources := by
  let k := publicKey b l
  have heads (j : Nat) (mem : j ∈ orders) :
      link (k.lists j).head? = readLE a.readByte (headField j) 8 :=
    (l.resources.heap.heads j (mem_orders.mp mem).2).symm
  unfold Public.pick selection select
  rw [publicRequest]
  cases requestedOrder (requestBytes a) with
  | none => rfl
  | some want =>
    let f := fun j => decide (want ≤ j ∧ blockBytes j ≤ blockBytes k.top ∧ link (k.lists j).head? ≠ noBlock)
    let g := fun j => decide (want ≤ j ∧ blockBytes j ≤ blockBytes k.top ∧ readLE a.readByte (headField j) 8 ≠ noBlock)
    have tests : ∀ j ∈ orders, f j = g j := by
      intro j hj
      unfold f g
      rw [heads j hj]
    have same (xs : List Nat) (eq : ∀ j ∈ xs, f j = g j) : xs.find? f = xs.find? g := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        rw [List.find?_cons,List.find?_cons,eq j List.mem_cons_self,
          ih (fun x mem => eq x (List.mem_cons_of_mem _ mem))]
    change (orders.find? f).bind (fun j => some (want,j,link (k.lists j).head?)) =
      (orders.find? g).bind (fun j => some (want,j,readLE a.readByte (headField j) 8))
    rw [same orders tests]
    cases found : orders.find? g with
    | none => rfl
    | some j =>
      change some (want,j,link (k.lists j).head?) = _
      rw [heads j (List.mem_of_find?_eq_some found)]
      rfl

theorem allocKey (l : Layout a) {p : HeapAlloc.Registered.Buffers} {m : Bytes}
    (view : ∀ i < a.bytes, HeapAlloc.Registered.stateBytes m p i = a.readByte i)
    (request : HeapAlloc.Registered.requestWord m p = requestBytes a) :
    HeapAlloc.Registered.publicKey m p = (publicKey b l).alloc p := by
  let h := l.resources.heap
  let h' := StreamDropRx.viewHeap h view
  have start : readLE (HeapAlloc.Registered.stateBytes m p) heapOffsetField 8 = a.heap.start := by
    rw [l.resources.region]
    exact h'.startWord
  have size : readLE (HeapAlloc.Registered.stateBytes m p) heapSizeField 8 = blockBytes h.top := h'.size
  have heads : (orders.map fun j => readLE (HeapAlloc.Registered.stateBytes m p) (headField j) 8) =
      orders.map fun j => link ((publicKey b l).lists j).head? :=
    List.map_inj_left.mpr fun j hj => h'.heads j (mem_orders.mp hj).2
  unfold HeapAlloc.Registered.publicKey Public.alloc
  dsimp only
  rw [start,size,request,publicRequest,heads,publicSelection,
    HeapAlloc.Registered.select_congr (headView h view)]
  change HeapAlloc.Registered.Public.mk _ _ _ _ _ ((selection l.resources).map _) = _
  cases ok : selection l.resources with
  | none => rfl
  | some pick =>
    obtain ⟨want,order,base⟩ := pick
    have ch := Carve.choose (h := h) ok
    have head : (h'.freeList order)[0]? = some base := by
      change (h.freeList order)[0]? = _
      rw [ch.head];rfl
    have next := (h'.links _ _ _ head).1
    change readLE (HeapAlloc.Registered.stateBytes m p) (h.start+base+8) 8 = link (h.freeList order)[1]? at next
    have eq : a.heap.start = h.start := by rw [l.resources.region]
    simp only [Option.map_some,publicKey,geometry,eq,next]
    rfl

theorem freeKey (l : Layout a) (ok : selection l.resources = some (want,order,base))
    {p : HeapFree.Registered.Buffers} {m : Bytes}
    (h : Heap (HeapFree.Registered.stateBytes m p) p.extent)
    (request : HeapFree.Registered.offsetWord m p = payload a.historyBlock)
    (blocks : h.blocks = (stagedHeap l ok).blocks)
    (lists : h.freeList = (stagedHeap l ok).freeList)
    (start : h.start = l.resources.heap.start) (top : h.top = l.resources.heap.top) :
    HeapFree.Registered.publicKey m p h = (publicKey b l).free p base want order := by
  have eq : l.resources.heap.start = a.heap.start := by rw [l.resources.region]
  unfold HeapFree.Registered.publicKey
  rw [request,blocks,lists,start,top,eq]
  rfl

end Quic.HistoryReserve.Registered
