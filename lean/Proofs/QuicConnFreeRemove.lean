import Proofs.QuicConnFreeQueues

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.StreamDropRx (write_other)
open Quic.StreamFree (shape schedule)

variable {l : Layout} {ss : List Member} {s : Member}

theorem Transfer.send (t : Transfer h k xs) (q : StreamDrop.Chain h i ys)
    (heads : readLE u (StreamDrop.headField i) 8 = readLE m (StreamDrop.headField i) 8)
    (apart : ∀ off ∈ ys, off ∉ xs) : StreamDrop.Chain k i ys := by
  refine ⟨q.distinct, heads.trans q.head, ?_, ?_⟩
  · intro j off hit
    have member := List.mem_of_getElem? hit
    obtain ⟨b, pick⟩ := q.allocated off member
    exact (t.next pick (apart off member)).trans (q.links j off hit)
  · intro off mem
    exact (t.allocation off).mpr ⟨apart off mem, q.allocated off mem⟩

theorem Transfer.receive (t : Transfer h k xs) (q : StreamDropRx.Chain h i ys)
    (heads : readLE u (StreamDropRx.headField i) 8 = readLE m (StreamDropRx.headField i) 8)
    (apart : ∀ off ∈ ys, off ∉ xs) : StreamDropRx.Chain k i ys := by
  refine ⟨q.distinct, heads.trans q.head, ?_, ?_⟩
  · intro j off hit
    have member := List.mem_of_getElem? hit
    obtain ⟨b, pick⟩ := q.allocated off member
    exact (t.next pick (apart off member)).trans (q.links j off hit)
  · intro off mem
    exact (t.allocation off).mpr ⟨apart off mem, q.allocated off mem⟩

theorem reindex {j : Nat} {tail : List Nat}
    (a : StreamFree.Links (l.focus i xs) m p ys) :
    StreamFree.Links (l.focus j tail) m p ys := by
  induction a with
  | nil last => exact .nil last
  | cons next valid live owner _ ih => exact .cons next valid live owner ih

theorem Directory.ready (d : Directory l h (s :: ss))
    (disjoint : (s.blocks ++ ss.flatMap Member.blocks).Nodup) :
    StreamFree.Input (l.focus s.index (ss.map Member.index)) h s.tx s.rx := by
  have both := d.queues s List.mem_cons_self
  have bounds : StreamFree.Bounds (l.focus s.index (ss.map Member.index)) h.start :=
    ⟨d.bounds.connBound, d.bounds.ownerBound, d.bounds.streamBound, d.bounds.extent⟩
  have hdr := d.header
  exact ⟨⟨bounds, ⟨hdr.connTable, hdr.connCount, hdr.streamTable, hdr.streamCount, hdr.live⟩,
    d.unique, reindex (l := l) (i := 0) (xs := []) d.links⟩, both.1, both.2,
    (List.nodup_append.mp disjoint).1⟩

def focus (l : Layout) (s : Member) (ss : List Member) :=
  l.focus s.index (ss.map Member.index)

/-- Head removal has no search predecessor. The only change to the
    connection is the new head, including NONE on the last pass. -/
structure Removed (l : Layout) (s : Member) (ss : List Member) {m u : Bytes} {n : Nat}
    (h : Heap m n) (k : Heap u n) : Prop extends Transfer h k s.blocks where
  result : StreamFree.Result (focus l s ss) n m s.tx s.rx u
  survives : StreamFree.Survives (focus l s ss) m u
  plan : StreamFree.Plan (focus l s ss) n h.start .enter m
    (schedule (focus l s ss) n (shape h) s.tx s.rx) .returned u
  outside : ∀ pos width, fixedBytes ≤ pos → pos + width ≤ h.start →
    (pos + width ≤ l.base.slot s.index ∨ l.base.slot s.index + 352 ≤ pos) →
    (pos + width ≤ l.base.root ∨ l.base.root + 8 ≤ pos) →
    readLE u pos width = readLE m pos width

theorem remove (data : StreamFree.Input (focus l s ss) h s.tx s.rx) :
    ∃ u, ∃ k : Heap u n, Removed l s ss h k := by
  let a := focus l s ss
  have d := data.directory
  obtain ⟨ws, mid, send, fit, first, rest, path, updateEq⟩ :=
    StreamFree.send_plan (start := h.start) d.slot data.send
  have rem := path.receiver (done := StreamDrop.receiveDone m a.stream)
    ⟨d.slot, data.receive, rfl⟩ data.separate
  obtain ⟨rs, last, receive, capacity, second, fresh, receiveDone⟩ :=
    drained_receive (l := a) (start := h.start) rem.slot rem.chain
  have drained := (drained_send path).append receiveDone
  have ready := (d.send h.startWord send).1
  have terminal := (ready.receive (rest.startWord.trans (drained_send path).start) receive).1
  have usable : StreamFree.Directory a last fresh.start := drained.start.symm ▸ terminal
  obtain ⟨result, lives, _⟩ := StreamFree.complete d send fit rest (drained_send path).start
    (drained_send path).top (drained_send path).allocation receive capacity
    ⟨fresh, receiveDone.start, receiveDone.top, receiveDone.allocation⟩
  have splice := Transfer.edit fresh usable.edits.1
  have reset := Transfer.edit (StreamFree.heapAfterEdit fresh usable.edits.1) usable.edits.2
  have changes := drained.toTransfer.trans (splice.trans reset)
  simp only [List.append_nil] at changes
  refine ⟨_, StreamFree.heapAfterFinish fresh usable, changes, result, lives, ?_, ?_⟩
  · unfold schedule
    rw [updateEq]
    exact .cons (.enter d) (first.append (second.append (StreamFree.unlink_plan terminal)))
  · intro pos width low high slot root
    have keep := drained.outside pos width low high slot
    unfold StreamFree.finish
    rw [write_other _ (StreamFree.clear a) _ _ (by
      change l.base.slot s.index + 4 + 4 ≤ pos ∨ pos + width ≤ l.base.slot s.index + 4
      omega)]
    exact (write_other _ (StreamFree.bypass a) _ _ root.symm).trans keep

end Quic.ConnFree
