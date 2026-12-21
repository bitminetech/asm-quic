import Proofs.QuicStreamTellStableDirectory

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

variable {keep : Nat → Prop}

structure Owned {b : Buffers} {m : Bytes} (h : Heap (localBytes b m) b.extent)
    (tx : List Nat) (xs : List Segment) : Prop where
  input : StreamFree.Input b.layout h tx (xs.map Segment.block)
  contents : ∀ x ∈ xs, SegmentAt (localBytes b m) x
  owns : ∀ x ∈ xs, ∃ c, allocatedBlock h x.block = some c ∧
    headerBytes + 24 + x.data.length ≤ blockBytes c.order

theorem Inputs.owned (input : Inputs b m xs tx) : Owned input.heap tx xs :=
  ⟨input.owner,input.contents,input.owns⟩

theorem Owned.slot (src : Owned h tx xs) : b.layout.stream+352 ≤ h.start :=
  (src.input.directory.slot (heap := h)).beforeHeap

theorem Owned.span (src : Owned h tx xs) (hx : x ∈ xs) : BlockSpan b x := by
  obtain ⟨c,hit,size⟩ := src.owns _ hx
  obtain ⟨mem,_,pos⟩ := allocatedBlock_spec hit
  have align := (HeapFree.block_bounds h mem).1
  have base := h.startAligned
  have before := src.slot
  have bound := h.containsHeap.2
  have fits := (h.headers c mem).2.2.2.1
  unfold payloadOffset headerBytes at pos
  unfold headerBytes at size
  exact ⟨by omega,by omega,by omega⟩

theorem Owned.transfer {ys : List Segment} (src : Owned h tx xs) (g : Geometry p b)
    (stable : Stable h k keep) (sub : ∀ x ∈ ys, x ∈ xs)
    (saved : ∀ addr ∈ tx, keep addr)
    (tail : ∀ addr ∈ ys.map Segment.block, addr ∈ xs.map Segment.block ∧ keep addr)
    (sep : (tx ++ ys.map Segment.block).Nodup)
    (nd : (ys.map Segment.block).Nodup)
    (head : readLE (localBytes b t) (b.layout.stream+304) 8 = firstBlock ys)
    (links : ∀ i addr, (ys.map Segment.block)[i]? = some addr →
      readLE (localBytes b m) addr 8 = ((ys.map Segment.block)[i+1]?).getD 0) :
    Owned k tx ys := by
  refine ⟨⟨stable.directory g src.input.directory,stable.send g src.slot src.input.send saved,
    ⟨nd,head,?_,?_⟩,sep⟩,?_,?_⟩
  · intro i addr hit
    obtain ⟨old,survives⟩ := tail _ (List.mem_of_getElem? hit)
    exact (stable.link (src.input.receive.allocated _ old) survives).trans (links _ _ hit)
  · intro addr hit
    obtain ⟨old,survives⟩ := tail _ hit
    obtain ⟨c,pick⟩ := src.input.receive.allocated _ old
    exact ⟨c,stable.pick _ _ survives pick⟩
  · intro y hit
    have old := sub y hit
    obtain ⟨c,pick,fit⟩ := src.owns _ old
    exact stable.segment (src.contents _ old) (tail _ (List.mem_map.mpr ⟨y,hit,rfl⟩)).2 pick fit
  · intro y hit
    obtain ⟨c,pick,fit⟩ := src.owns _ (sub _ hit)
    exact ⟨c,stable.pick _ _ (tail _ (List.mem_map.mpr ⟨y,hit,rfl⟩)).2 pick,fit⟩

theorem Owned.edited (src : Owned h tx xs) (g : Geometry p b) (e : Edits b m t)
    (head : readLE (localBytes b t) (b.layout.stream+304) 8 = firstBlock xs) :
    Owned (e.heap g h src.slot) tx xs :=
  src.transfer g (e.stable (h := h) g src.slot (fun _ => True)) (fun _ h => h)
    (fun _ _ => trivial) (fun _ h => ⟨h,trivial⟩) src.input.separate src.input.receive.distinct
    head src.input.receive.links

theorem removeHead {addr : Nat} {rest : List Nat} (sep : (tx ++ addr :: rest).Nodup) :
    (∀ u ∈ tx, u ≠ addr) ∧ (tx ++ rest).Nodup := by
  induction tx with
  | nil => exact ⟨by simp,(List.nodup_cons.mp sep).2⟩
  | cons u tx ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp sep
    obtain ⟨other,tail⟩ := ih nd
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,tail⟩⟩
    · intro v hit eq
      rcases List.mem_cons.mp hit with rfl | found
      · exact away (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl eq))))
      · exact other _ found eq
    · intro hit
      exact away (List.mem_append.mpr ((List.mem_append.mp hit).imp_right (List.mem_cons_of_mem _)))

theorem Owned.released (src : Owned h tx (x::xs)) (g : Geometry p b) (e : Edits b m t)
    (head : readLE (localBytes b t) (b.layout.stream+304) 8 = firstBlock xs)
    (pick : allocatedBlock (e.heap g h src.slot) x.block = some a) :
    Owned (nextHeap (e.heap g h src.slot) pick) tx xs := by
  obtain ⟨saved,sep⟩ := removeHead (addr := x.block) (rest := xs.map Segment.block) src.input.separate
  obtain ⟨away,nd⟩ := List.nodup_cons.mp (show (x.block :: xs.map Segment.block).Nodup from
    src.input.receive.distinct)
  refine src.transfer g (Stable.release (h := h) e g src.slot pick) (fun _ => List.mem_cons_of_mem _)
    saved (fun addr hit => ⟨List.mem_cons_of_mem _ hit,fun eq => away (eq ▸ hit)⟩)
    sep nd ?_ ?_
  · have := g.fixed
    have := g.slot
    have := g.conn
    have slot : b.layout.stream+352 ≤ (e.heap g h src.slot).start := src.slot
    exact (releaseField pick (d := b.layout.stream+304) (w := 8)
      (.inr ⟨by unfold fixedBytes;omega,by omega⟩)).trans head
  · intro i addr hit
    exact src.input.receive.links (i+1) addr hit

end Quic.StreamTell.Registered
