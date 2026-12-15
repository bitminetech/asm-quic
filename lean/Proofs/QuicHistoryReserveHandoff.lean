import Proofs.QuicStreamDropRxView
import Proofs.QuicHeapAllocPublic
import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveProgress
import Proofs.QuicHistoryReserveEdges

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


open Quic.StreamDropRx (viewHeap view_read viewAfter fold_view)
variable {m u : Bytes} {n req : Nat}

theorem headView (h : Heap m n) (view : ∀ i < n, u i = m i) :
    ∀ k ∈ orders, readLE u (headField k) 8 = readLE m (headField k) 8 := by
  intro k mem
  have fit := head_fits (mem_orders.mp mem).2
  have := h.containsHeap
  exact view_read view (by omega)

theorem resultView (h : Heap m n) (view : ∀ i < n, u i = m i) :
    result u req = result m req := by
  let h' := viewHeap h view
  have used : readLE u heapUsedField 8 = readLE m heapUsedField 8 :=
    view_read view (by have := h.containsHeap;unfold fixedBytes heapUsedField at *;omega)
  unfold result
  rw [h'.size,h.size,show h'.top = h.top by rfl,
    HeapAlloc.Registered.select_congr (headView h view)]
  cases ok : select m (blockBytes h.top) req with
  | none => rfl
  | some x =>
    obtain ⟨want,order,base⟩ := x
    have ch := Carve.choose (h := h) ok
    have within : h.start + base + 24 ≤ n := (HeapFree.block_bounds h ch.found).2
    have addr : readLE u (h.start+base+8) 8 = readLE m (h.start+base+8) 8 :=
      view_read view (by omega)
    rw [h'.startWord,h.startWord,show h'.start = h.start by rfl,used]
    dsimp only
    rw [addr]

theorem allocationBytes {p : HeapAlloc.Registered.Buffers}
    (h : Heap m p.extent)
    (view : ∀ i < p.extent, HeapAlloc.Registered.stateBytes u p i = m i)
    (request : HeapAlloc.Registered.requestWord u p = req)
    (separate : p.payload.toNat + 8 ≤ p.state.toNat ∨ p.state.toNat + p.extent ≤ p.payload.toNat) :
    HeapAlloc.Registered.expected u p = result m req ∧
    ∀ i < p.extent, HeapAlloc.Registered.stateBytes (HeapAlloc.Registered.outputBytes u p) p i =
      (result m req).after m i := by
  have eq : HeapAlloc.Registered.expected u p = result m req := by
    unfold HeapAlloc.Registered.expected
    rw [request,resultView h view]
  refine ⟨eq,fun i hi => ?_⟩
  change HeapAlloc.Registered.outputBytes u p (p.state.toNat+i) = _
  unfold HeapAlloc.Registered.outputBytes
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,eq]
  exact fold_view view _ i hi

theorem readOutput (u : Bytes) (i v : Nat) (fit : v < 2^64) :
    readLE ((Write.mk i 8 v).apply u) i 8 = v :=
  Carve.readWritten u ⟨i,8,v⟩ (.inr rfl) fit

attribute [local irreducible] HeapAlloc.Registered.expected readLE

theorem allocationWord {p : HeapAlloc.Registered.Buffers}
    (fit : (HeapAlloc.Registered.expected u p).payload < 2^64) :
    readLE (HeapAlloc.Registered.outputBytes u p) p.payload.toNat 8 =
      (HeapAlloc.Registered.expected u p).payload := by
  let v := (HeapAlloc.Registered.expected u p).payload
  let w := Write.mk p.payload.toNat 8 v
  have eq : readLE (HeapAlloc.Registered.outputBytes u p) p.payload.toNat 8 =
      readLE (w.apply u) p.payload.toNat 8 := by
    apply StreamDropRx.readLE_agree
    intro j hj
    unfold HeapAlloc.Registered.outputBytes
    rw [if_pos (by omega),Write.apply,if_pos (by unfold w;dsimp;omega)]
  rw [eq]
  exact readOutput u p.payload.toNat v fit

theorem releaseBytes {p : HeapFree.Registered.Buffers}
    (h : Heap m p.extent)
    (view : ∀ i < p.extent, HeapFree.Registered.stateBytes u p i = m i)
    (request : HeapFree.Registered.offsetWord u p = req) :
    ∀ i < p.extent, HeapFree.Registered.stateBytes
      (HeapFree.Registered.outputBytes u p (viewHeap h view)) p i = HeapFree.after h req i := by
  intro i hi
  change HeapFree.Registered.outputBytes u p (viewHeap h view) (p.state.toNat+i) = _
  unfold HeapFree.Registered.outputBytes
  rw [if_pos (by omega),Nat.add_sub_cancel_left,request]
  exact viewAfter h view req i hi

end Quic.HistoryReserve.Registered
