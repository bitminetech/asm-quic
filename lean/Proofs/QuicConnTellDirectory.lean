import Proofs.QuicConnTellReceiveState
import Proofs.QuicStreamFreeSchedule

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.StreamTell (State Segment takeData retain)
open Quic.StreamTell.Registered (Matches put consume dropHead keepSuffix afterCredit
  willRelease beforeRelease finishArena ReceiveChanges NoticeChanges)
open Quic.StreamDropRx (heapAfterRelease viewHeap)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {m t u : Bytes} {n start : Nat} {l : StreamFree.Layout}
    {h : Heap m n} {k : Heap t n} {keep edit : Nat → Prop}
    {s out : State} {q : StreamTell.Request} {rs : List Nat} {more : Bool}
    {x : Segment} {xs : List Segment}

structure DirectoryAt (l : StreamFree.Layout) (m : Bytes) (start : Nat) (ids : List Nat) : Prop where
  bounds : StreamFree.Bounds l start
  header : StreamFree.Header l m
  unique : ids.Nodup
  links : StreamFree.Links l m l.root ids

theorem DirectoryAt.view {ids} (src : DirectoryAt l m start ids) (high : start ≤ n)
    (eq : Matches n t m) : DirectoryAt l t start ids := by
  have b := src.bounds
  have root := b.root_fit
  have lim := b.extent
  have base := root.1
  unfold fixedBytes at base
  have read (d w : Nat) (fit : d+w ≤ n) := StreamDropRx.view_read eq fit
  refine ⟨b,⟨(read 912 8 (by omega)).trans src.header.connTable,
    (read 920 8 (by omega)).trans src.header.connCount,
    (read 928 8 (by omega)).trans src.header.streamTable,
    (read 936 8 (by omega)).trans src.header.streamCount,
    (read (l.conn+4) 4 (by unfold StreamFree.Layout.root at root;omega)).trans src.header.live⟩,
    src.unique,src.links.rebase ((read l.root 8 (by omega)).trans src.links.front_eq) ?_⟩
  intro j mem
  have := b.slot_fit (src.links.valid mem)
  exact ⟨read _ _ (by omega),read _ _ (by omega),
    read _ _ (by unfold StreamFree.Layout.next;omega)⟩

theorem Transit.directory (e : Transit h k (FlowEdit l) keep rs)
    (src : StreamFree.Directory l m h.start) : StreamFree.Directory l t k.start := by
  have w := Window.ofDirectory (h := h) src
  obtain ⟨low,middle,table,high⟩ := w
  have head (i : Nat) (fit : i+8 ≤ 960) :=
    e.field i 8 (.inl fit) (by unfold FlowEdit SlotEdit fixedBytes at *;intros;omega)
  have live := e.field (l.conn+4) 4 (.inr ⟨by omega,by omega⟩)
    (by unfold FlowEdit SlotEdit;intros;omega)
  have root := e.field l.root 8 (.inr ⟨src.bounds.root_fit.1,by unfold StreamFree.Layout.root;omega⟩)
    (by unfold FlowEdit SlotEdit StreamFree.Layout.root;intros;omega)
  rw [e.start]
  refine ⟨src.bounds,⟨(head 912 (by decide)).trans src.header.connTable,
    (head 920 (by decide)).trans src.header.connCount,(head 928 (by decide)).trans src.header.streamTable,
    (head 936 (by decide)).trans src.header.streamCount,live.trans src.header.live⟩,
    src.unique,src.links.rebase (root.trans src.links.front_eq) ?_⟩
  intro j hit
  have fit := src.bounds.slot_fit (src.links.valid hit)
  have same (i width : Nat) (lo : l.slot j ≤ i) (hi : i+width ≤ l.slot j+32) :
      readLE t i width = readLE m i width := by
    apply e.field i width (.inr ⟨by omega,by omega⟩)
    unfold FlowEdit SlotEdit StreamFree.Layout.stream StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride at *
    intros
    omega
  exact ⟨same _ _ (by omega) (by omega),same _ _ (by omega) (by omega),
    same _ _ (by unfold StreamFree.Layout.next;omega) (by unfold StreamFree.Layout.next;omega)⟩

def VisitEdit (l : StreamFree.Layout) (i : Nat) := FlowEdit l i ∨ RetireEdit l i

def releasedBlocks (tx : List Nat) (s : State) :=
  s.released ++ (if s.freed then tx ++ s.queue.map Segment.block else [])

def retainedSlots (l : StreamFree.Layout) (s : State) :=
  if s.freed then l.survivors else l.members

structure Visited (l : StreamFree.Layout) (h : Heap m n) (t : Bytes) (keep : Nat → Prop)
    (tx : List Nat) (out : State) where
  heap : Heap t n
  progress : Transit h heap (VisitEdit l) keep (releasedBlocks tx out)
  directory : DirectoryAt l t heap.start (retainedSlots l out)
  credit : CreditView l t out

variable {tx : List Nat}

theorem retainedVisit (e : Transit h k (FlowEdit l) keep out.released)
    (src : StreamFree.Directory l m h.start) (v : CreditView l t out) (live : out.freed = false) :
    Nonempty (Visited l h t keep tx out) := by
  have d := e.directory src
  have seq : releasedBlocks tx out = out.released := by simp [releasedBlocks,live]
  have ids : retainedSlots l out = l.members := by simp [retainedSlots,live]
  exact ⟨⟨k,by rw [seq];exact e.widen (fun _ h => .inl h) (fun _ h => h),
    by rw [ids];exact ⟨d.bounds,d.header,d.unique,d.links⟩,v⟩⟩

theorem Visited.view (v : Visited l h t keep tx out) (eq : Matches n u t) :
    Nonempty (Visited l h u keep tx out) := by
  let y := viewHeap v.heap eq
  have step := v.progress.thenStep (Transit.view _ y eq)
  have high : v.heap.start ≤ n := by have := v.heap.containsHeap;omega
  have low := connBounds v.directory.bounds
  have middle := v.directory.bounds.extent
  exact ⟨⟨y,by simpa only [List.append_nil] using step,
    v.directory.view high eq,v.credit.view (by omega) eq⟩⟩

theorem Visited.prepend (v : Visited l k u keep tx out) (e : Transit h k (FlowEdit l) keep []) :
    Nonempty (Visited l h u keep tx out) :=
  ⟨⟨v.heap,(e.widen (fun _ h => Or.inl h) (fun _ h => h)).thenStep v.progress,v.directory,v.credit⟩⟩

end Quic.ConnTell.Registered
