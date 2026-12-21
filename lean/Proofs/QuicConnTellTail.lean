import Proofs.QuicConnTellOwned
import Proofs.QuicConnTellFocus

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec)
open Quic.StreamTell (Segment)
open Quic.StreamTell.Registered (read64At SegmentAt byteRun)

set_option maxHeartbeats 3000000

variable {l : Layout} {m t : Bytes} {n : Nat} {h : Heap m n} {k : Heap t n}
    {keep edit : Nat → Prop} {rs prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State}

def keepTail (tx : Nat → List Nat) (xs : List Stream) (addr : Nat) := addr ∈ xs.flatMap (blocks tx)

def survived (prior : List Nat) (x : Stream) (out : StreamTell.State) :=
  if out.freed then prior else prior ++ [x.index]

theorem unlabel {pos : Nat} {is : List Nat}
    (links : StreamFree.Links (l.focus prior x.index (xs.map Stream.index)) m pos is) :
    StreamFree.Links l.base m pos is := by
  induction links with
  | nil last => exact .nil last
  | cons link valid live owner _ ih => exact .cons link valid live owner ih

theorem Pending.validSlot (src : Pending l h tx prior xs) {y : Stream} (mem : y ∈ xs) :
    y.index < l.streams :=
  src.links.valid (List.mem_append_right _ (List.mem_map_of_mem mem))

theorem Pending.view (src : Pending l h tx prior xs) (eq : StreamTell.Registered.Matches n t m) :
    Pending l (StreamDropRx.viewHeap h eq) tx prior xs := by
  have d : DirectoryAt l.base m h.start (prior ++ xs.map Stream.index) :=
    ⟨src.bounds,src.header,src.unique,src.links⟩
  have next := d.view (by have := h.containsHeap;omega) eq
  have step := Transit.view (edit := fun _ => False) (keep := fun _ => True)
    h (StreamDropRx.viewHeap h eq) eq
  refine ⟨src.bounds,next.header,src.unique,next.links,src.separate,?_⟩
  intro y mem
  apply (src.owned y mem).transfer step _ (fun _ _ => trivial)
  intro i w fit _
  have slot : l.slot y.index+352 ≤ h.start := (src.bounds.slot_fit (src.validSlot mem)).2.1
  have := h.containsHeap
  exact StreamDropRx.view_read eq (by omega)

theorem Pending.separated (src : Pending l h tx prior (x::xs)) :
    (∀ addr ∈ tx x.index, ¬ keepTail tx xs addr) ∧ QueueLive h (keepTail tx xs) x.queue := by
  obtain ⟨nd,_,apart⟩ := splitBlocks src
  refine ⟨fun addr mem hit => apart addr (List.mem_append_left _ mem) addr hit rfl,
    (List.pairwise_append.mp nd).2.1,?_,(src.owned x List.mem_cons_self).owns⟩
  exact fun y mem hit =>
    apart y.block (List.mem_append_right _ (List.mem_map_of_mem mem)) _ hit rfl

theorem Pending.tail (src : Pending l h tx prior (x::xs))
    (after : Visited (l.focus prior x.index (xs.map Stream.index)) h t (keepTail tx xs)
      (tx x.index) out) : Pending l after.heap tx (survived prior x out) xs := by
  let r := l.focus prior x.index (xs.map Stream.index)
  have ids : retainedSlots r out = survived prior x out ++ xs.map Stream.index := by
    simp only [retainedSlots,survived,r,Layout.focus,StreamFree.Layout.survivors,StreamFree.Layout.members]
    split <;> simp
  have d : DirectoryAt r t after.heap.start (survived prior x out ++ xs.map Stream.index) :=
    ids ▸ after.directory
  have b := d.bounds
  have a := d.header
  refine ⟨⟨b.connBound,b.ownerBound,b.streamBound,b.extent⟩,
    ⟨a.connTable,a.connCount,a.streamTable,a.streamCount,a.live⟩,d.unique,
    unlabel (x := x) (xs := xs) (prior := prior) d.links,(splitBlocks src).2.1,?_⟩
  intro y mem
  have hy : y ∈ x::xs := .tail _ mem
  have nd := src.unique
  rw [List.map_cons] at nd
  have ne : y.index ≠ x.index := by
    intro bad
    have present : y.index ∈ xs.map Stream.index := List.mem_map_of_mem mem
    exact (List.nodup_cons.mp (List.pairwise_append.mp nd).2.1).1 (bad ▸ present)
  refine (src.owned y hy).transfer after.progress
    (after.progress.otherSlot (x := x) (xs := xs) src.bounds (src.validSlot hy) ne) ?_
  intro addr hit
  exact List.mem_flatMap.mpr ⟨y,mem,hit⟩

end Quic.ConnTell.Registered
