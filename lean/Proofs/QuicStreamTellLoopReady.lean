import Proofs.QuicStreamTellLoopCore

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

open Quic.StreamFree (Shape shape advance)

set_option maxRecDepth 50000

variable {initial : Bytes} {start : Nat} {top : Shape}

structure LoopReady (b : Buffers) (initial m : Bytes) (start : Nat) (q : Request) (s : State)
    (tx : List Nat) (top : Shape) : Prop where
  list : PublishedList b initial m start q s
  valid : Valid q s
  fields : Snapshot b m q s
  arena : ∃ h : Heap (localBytes b m) b.extent, Owned h tx s.queue ∧ shape h = top

def publicHeap (p : Profile) (b : Buffers) (calls : Calls p) (top : Shape) (off : Nat) :
    HeapFree.Registered.Public :=
  ⟨heapArgs p b calls,off,top.start,top.top,top.blocks,top.lists⟩

theorem LoopReady.front (ok : LoopReady b initial m start q s tx top) : Front b m s := by
  obtain ⟨h,own,_⟩ := ok.arena
  exact ok.fields.front own

theorem LoopReady.handles (ok : LoopReady b initial m start q s tx top) (g : Geometry p b) :
    HandleData b m q := by
  obtain ⟨h,own,_⟩ := ok.arena
  exact ok.fields.handles g own

theorem Inputs.ready (input : Inputs b m xs tx) (g : Geometry p b) :
    LoopReady b m m (readState b m xs).count (readRequest b m) (readState b m xs) tx (shape input.heap) :=
  ⟨input.list g,input.valid,Snapshot.initial _ _ _,input.heap,input.owned,rfl⟩

theorem LoopReady.opened (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (enough : 40 ≤ room q s) :
    LoopReady b initial (Registered.opened b m q s.count (flags s)) start q (afterOpen q s) tx top := by
  obtain ⟨h,own,eq⟩ := ok.arena
  have ready := ok.list.source.ready ok.list.aligned enough (n := 40) (by decide) (by decide)
  have lst := ok.list.opened g enough
  have e := Edits.opened (s := s) g ready q
  exact ⟨lst,Valid.opened ok.valid lst,ok.fields.opened g ready,e.heap g h own.slot,
    own.edited g e (ok.front.opened g ready q).head,eq⟩

theorem LoopReady.detach (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (queue : s.queue = x::xs) (pos : x.offset = s.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q s) (full : selectedSize q s x = x.data.length) :
    readLE (localBytes b m) x.block 8 = firstBlock xs ∧
    ∃ (heap : Heap (localBytes b (detached b m q s x xs)) b.extent) (c : Block),
      allocatedBlock heap x.block = some c ∧ shape heap = top ∧
      LoopReady b initial (freedMemory b heap x.block) start q (received s x xs (selectedSize q s x))
        tx (advance b.extent top x.block) := by
  obtain ⟨h,own,eq⟩ := ok.arena
  have hit : x ∈ s.queue := by rw [queue];exact List.mem_cons_self
  have positive := (ok.valid.extent x hit).1
  have e := Edits.detached g ok.list enough positive xs
  have src : Owned h tx (x::xs) := queue ▸ own
  have link : readLE (localBytes b m) x.block 8 = firstBlock xs :=
    (StreamDropRx.chain_cons_head (off := x.block) (rest := xs.map Segment.block) src.input.receive).2
  let heap := e.heap g h src.slot
  have slot : b.layout.stream+352 ≤ heap.start := src.slot
  obtain ⟨c,found,_⟩ := own.owns _ hit
  have pick : allocatedBlock heap x.block = some c := found
  have head : readLE (localBytes b (detached b m q s x xs)) (b.layout.stream+304) 8 = firstBlock xs :=
    storedHead g _ (link ▸ StreamDropRx.readLE_bound (localBytes b m) x.block 8)
  have data := ok.list.data g (own.span hit) (own.contents _ hit) enough positive
  have countedList : PublishedList b initial (counted b m q s x) start q
      (takeData s x (selectedSize q s x)) := data.counters g _ _ _
  have records : PublishedList b initial (detached b m q s x xs) start q
      (received s x xs (selectedSize q s x)) :=
    countedList.store g (g.streamRead (d := 304) (by decide) (by decide)) _ rfl rfl
  have lst := records.release g heap x.block
  refine ⟨link,heap,c,pick,eq,lst,Valid.received ok.valid queue pos full lst,
    (ok.fields.detached g ok.list enough positive xs).release g slot pick,
    nextHeap heap pick,src.released g e head pick,?_⟩
  have shapeEq : shape heap = top := eq
  rw [← shapeEq,StreamFree.advance_eq pick]
  rfl

end Quic.StreamTell.Registered
