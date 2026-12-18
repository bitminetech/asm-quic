import Proofs.QuicOnStreamWriteHeap

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (publicKey stateBytes requestWord select_congr)
open Quic.HistoryReserve.Registered (headView)

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}

def pick (x : Input) :=
  select x.arena (readLE x.arena heapSizeField 8) (16 + x.count)

def allocKey (p : Profile) (b : Buffers) (x : Input) : HeapAlloc.Registered.Public :=
  let start := readLE x.arena heapOffsetField 8
  ⟨b.allocBuffers p,16 + x.count,start,readLE x.arena heapSizeField 8,
    orders.map (fun k => readLE x.arena (headField k) 8),
    (pick x).map (fun (_,_,offset) => readLE x.arena (start + offset + 8) 8)⟩

attribute [local irreducible] readLE select

theorem Agrees.allocationKey (h : Agrees b m x) (nz : x.offset ≠ 0)
    (amt : wordAt m (b.request p) = BitVec.ofNat 64 (16 + x.count)) :
    publicKey m (b.allocBuffers p) = allocKey p b x ∧
    select (stateBytes m (b.allocBuffers p)) (readLE (stateBytes m (b.allocBuffers p)) heapSizeField 8)
      (requestWord m (b.allocBuffers p)) = pick x := by
  obtain ⟨heap,_⟩ := h.valid.owner nz
  have same : ∀ i < x.extent, stateBytes m (b.allocBuffers p) i = x.arena i :=
    fun i hi => h.state i (by rwa [h.extent])
  let actual := StreamDropRx.viewHeap heap same
  have start : readLE (stateBytes m (b.allocBuffers p)) heapOffsetField 8 = heap.start :=
    actual.startWord
  have size : readLE (stateBytes m (b.allocBuffers p)) heapSizeField 8 = blockBytes heap.top :=
    actual.size
  have heads := headView heap same
  have listed : (orders.map fun k => readLE (stateBytes m (b.allocBuffers p)) (headField k) 8) =
      orders.map fun k => readLE x.arena (headField k) 8 := List.map_inj_left.mpr heads
  have which : select (stateBytes m (b.allocBuffers p))
      (readLE (stateBytes m (b.allocBuffers p)) heapSizeField 8)
      (requestWord m (b.allocBuffers p)) = pick x := by
    rw [pick,size,heap.size,h.amount amt,select_congr heads]
  refine ⟨?_,which⟩
  unfold publicKey allocKey
  dsimp only
  rw [which,start,heap.startWord,size,heap.size,h.amount amt,listed]
  cases found : pick x with
  | none => rfl
  | some tuple =>
    obtain ⟨want,order,d⟩ := tuple
    unfold pick at found
    rw [heap.size] at found
    have ch := Carve.choose (h := heap) found
    have room : heap.start + d + 24 ≤ x.extent := (HeapFree.block_bounds heap ch.found).2
    have eq : readLE (stateBytes m (b.allocBuffers p)) (heap.start+d+8) 8 =
        readLE x.arena (heap.start+d+8) 8 := StreamDropRx.view_read same (by omega)
    simp only [Option.map_some,eq]

end Quic.OnStreamWrite.Registered
