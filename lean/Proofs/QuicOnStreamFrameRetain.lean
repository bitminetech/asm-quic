import Proofs.QuicSegmentAddSpace
import Proofs.QuicOnStreamFrameQueue

namespace Quic.OnStreamFrame.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.OnStopSending (Same)
open Quic.PeerStream.Registered (referenceSplit found missingResult localResult peerResult peerRun
  initiatorBound ordinalBound ordinal param)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {b : Buffers} {m mem : Bytes} {p : Profile} {r : Resources b m}

open Quic.OnResetStream.Registered (DataWrite Retained dataRead)
open Quic.StreamDropRx (StreamSlot Chain)
open Quic.SegmentAdd (Ordered Record left lengthAt right)

set_option maxHeartbeats 1800000

theorem orderedCopy {a t : Bytes} {lower : Nat} {xs : List Nat}
    (sorted : Ordered a lower xs)
    (same : ∀ i ∈ xs, left t i = left a i ∧ lengthAt t i = lengthAt a i) :
    Ordered t lower xs := by
  induction xs generalizing lower with
  | nil => trivial
  | cons i xs ih =>
    rw [Ordered] at sorted ⊢
    obtain ⟨l,n⟩ := same i (by simp)
    have hi : right t i = right a i := by rw [right,l,n,right]
    rw [l,hi]
    exact ⟨sorted.1,sorted.2.1,sorted.2.2.1,
      ih sorted.2.2.2 (fun j hj => same j (by simp [hj]))⟩

theorem Queue.store {n stream : Nat} {xs : List Nat} {h : Heap m n}
    (q : Queue h stream xs mem) (w : Write) (bounds : DataWrite h w)
    (live : WriteApart w (stream + 4) 4)
    (head : WriteApart w (StreamDropRx.headField stream) 8)
    (done : WriteApart w (stream + 312) 8) :
    Queue h stream xs (w.apply mem) := by
  obtain ⟨d,same,slot,chain,space,ordered⟩ := q
  have a : Retained h stream xs mem := ⟨d,same,slot,chain⟩
  obtain ⟨e,eq,slot',chain'⟩ := a.store w bounds live head
  have ok : DataWrite d w := ⟨bounds.1,by rw [same.start]; exact bounds.2⟩
  have fields : ∀ i ∈ xs, left (w.apply mem) i = left mem i ∧
      lengthAt (w.apply mem) i = lengthAt mem i := by
    intro i hi
    obtain ⟨b,_,_,pos,_⟩ := space i hi
    exact ⟨dataRead ok _ _ (.inr (by omega)),dataRead ok _ _ (.inr (by omega))⟩
  refine ⟨e,eq,slot',chain',?_,?_⟩
  · intro i hi
    unfold Record
    rw [eq.blocks,← same.blocks,eq.start,← same.start,(fields i hi).2]
    exact space i hi
  · rw [StreamDropRx.write_other _ _ _ _ done]
    exact orderedCopy ordered fields

theorem changeQueues (o : Owned r) (nz : (resolved r).offset ≠ 0) :
    Queue o.heap (resolved r).offset o.rx
      (credited (resolved r) (conn r) r.size) := by
  have q := o.resolve nz
  obtain ⟨d,same,slot,_⟩ := o.resolve nz
  have sep := (connectionBounds r nz).1
  have high := slot.beforeHeap
  rw [same.start] at high
  unfold StreamDropRx.streamBytes at high
  have low := slot.outsideFixed
  have owner : fixedBytes ≤ conn r := by
    simp only [conn,fixedBytes,StreamFree.Layout.conn,ConnAt.slotOffset,ConnAt.tableOffset]
    omega
  unfold credited
  dsimp only
  split
  · apply Queue.store
    apply Queue.store
    apply Queue.store q
    all_goals
      simp only [DataWrite,WriteApart,StreamDropRx.headField,
        RxLimits.streamSeenOffset,RxLimits.connectionSeenOffset,RxLimits.streamFinalOffset]
      omega
  apply Queue.store
  apply Queue.store q
  all_goals
    simp only [DataWrite,WriteApart,StreamDropRx.headField,
      RxLimits.streamSeenOffset,RxLimits.connectionSeenOffset,RxLimits.streamFinalOffset]
    omega

def Inserts (o : Owned r) :=
  (segmentInput o).request.start < (segmentInput o).request.stop

theorem boundedEq (n : Nat) (a : Bytes) : PeerStream.Registered.Agree n (bounded n a) a :=
  fun i hi => if_pos hi

theorem validSegment (o : Owned r) (nz : (resolved r).offset ≠ 0)
    (small : r.size.stop < StreamRead.streamLimit) (take : Inserts o) :
    ∃ v : SegmentAdd.Valid (segmentInput o), Same o.heap v.heap := by
  obtain ⟨h,same,slot,chain,space,order⟩ := changeQueues o nz
  let a := credited (resolved r) (conn r) r.size
  have hview := boundedEq b.extent a
  have fields : ∀ i ∈ o.rx, left (bounded b.extent a) i = left a i ∧
      lengthAt (bounded b.extent a) i = lengthAt a i := by
    intro i hi
    have live : SegmentAdd.Live h i (24 + lengthAt a i) := by
      obtain ⟨block,hb,free,pos,length⟩ := space i hi
      exact ⟨block,hb,free,pos,by rw [← Nat.add_assoc]; exact length⟩
    have bound := live.bounds
    exact ⟨hview.read (k := i+8) (w := 8) (by omega),
           hview.read (k := i+16) (w := 8) (by omega)⟩
  let d := StreamDrop.viewHeap h hview
  have room : ∀ i ∈ o.rx, Record d i := by
    intro i hi
    unfold Record
    rw [(fields i hi).2]
    exact space i hi
  have ordered : Ordered (bounded b.extent a) (segmentInput o).doneAt o.rx := by
    have fit := (selected_bounds r nz).1
    change Ordered _ (readLE (bounded b.extent a) ((resolved r).offset+312) 8) _
    rw [hview.read (by omega)]
    exact orderedCopy order fields
  have delivered : (segmentInput o).doneAt ≤ (segmentInput o).request.start := by
    have fit := (selected_bounds r nz).1
    change readLE (bounded b.extent a) ((resolved r).offset+312) 8 ≤ _
    rw [hview.read (by omega)]
    exact Nat.le_max_right _ _
  refine ⟨⟨d,StreamDrop.viewSlot hview slot,StreamDropRx.viewChain hview slot chain,
    room,ordered,delivered,Nat.le_of_lt take,small,?_⟩,
    ⟨same.start,same.top,same.blocks,same.freeList⟩⟩
  have data := r.payload
  simp only [Inserts,segmentInput,clipped,Span.stop,SegmentAdd.Request.count] at take ⊢
  omega

end Quic.OnStreamFrame.Registered
