import Proofs.QuicStreamTellLate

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

set_option maxRecDepth 50000

variable {initial : Bytes} {start : Nat} {top : StreamFree.Shape} {j : Late}

theorem Late.queue (j : Late) (q : Request) (s : State) : (j.result q s).queue = s.queue := by
  cases j <;> rfl

theorem Late.published (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (ready : ListReady b m s.count j.size) :
    PublishedList b initial (j.updated b m q s) start q (j.result q s) := by
  have body := lst.emit (e := j.notice q s) g
    (by rw [Late.sizeEq];exact Late.frame (s := s) ready g q) (Late.bytes (s := s) ready g q)
  exact body.store g (g.streamRead (d := j.offset) (by cases j <;> decide) (by decide)) _
    (by cases j <;> rfl) (by cases j <;> rfl)

theorem Late.valid (old : Valid q s) (lst : PublishedList b initial m start q (j.result q s)) :
    Valid q (j.result q s) := by
  refine ⟨by rw [lst.source.extent];exact lst.source.packed,lst.aligned,?_,?_,old.streams,?_,?_,?_,?_,?_⟩
  · cases j <;> exact old.peerLimit
  · cases j <;> exact old.peerDone
  · cases j with
    | ack => exact BitVec.le_refl _
    | _ => exact old.acked
  · cases j <;> exact ⟨old.credit.1,old.credit.2.1,⟨old.credit.2.2.1.1,old.credit.2.2.1.2⟩,old.credit.2.2.2⟩
  · cases j <;> exact old.ordered
  · cases j <;> exact old.extent
  · cases j <;> exact old.accounted

theorem Late.snapshot (src : Snapshot b m q s) (g : Geometry p b)
    (ready : ListReady b m s.count j.size) :
    Snapshot b (j.updated b m q s) q (j.result q s) := by
  have step := src.emit g (Late.frame (s := s) ready g q)
  cases j with
  | fin => exact (step.storeFlags g (flags s ||| 8448)).restate rfl rfl rfl rfl
  | reset => exact (step.storeFlags g ((flags s &&& ~~~8) ||| 16384)).restate rfl rfl rfl rfl
  | ack => exact (step.storeAck g q.acked).restate rfl rfl rfl rfl

theorem Late.effect (g : Geometry p b) (ready : ListReady b m s.count j.size) :
    Matches b.extent (localBytes b (j.updated b m q s))
      (put (localBytes b m) (b.layout.stream+j.offset) (j.value q s)) := by
  have frame : Matches b.extent (localBytes b (j.record b m q s)) (localBytes b m) :=
    (Late.frame (s := s) ready g q).localView g
  exact frame.putWord (g.streamAddr (d := j.offset) (by cases j <;> decide)) _

theorem LoopReady.notify (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (fits : j.size ≤ room q s) :
    LoopReady b initial (j.updated b m q s) start q (j.result q s) tx top := by
  obtain ⟨h,own,eq⟩ := ok.arena
  have ready := j.ready ok.list fits
  have lst := Late.published (s := s) ok.list g ready
  have em := Late.frame (s := s) ready g q
  have place := g.streamAddr (d := j.offset) (by cases j <;> decide)
  have change : Edits b m (j.updated b m q s) :=
    (em.edits g).store place (by cases j <;> simp only [Editable,Late.offset] <;> intros <;> omega) _
  have head : readLE (localBytes b (j.updated b m q s)) (b.layout.stream+304) 8 = firstBlock s.queue := by
    refine Eq.trans ?_ own.input.receive.head
    exact (localOther (j.record b m q s) (j.value q s) place (i := b.layout.stream+304) (w := 8)
      (by cases j <;> simp only [Late.offset] <;> omega)).trans
        (view_read (em.localView g) (by have := g.slot;omega))
  refine ⟨lst,Late.valid ok.valid lst,Late.snapshot ok.fields g ready,change.heap g h own.slot,?_,eq⟩
  rw [Late.queue]
  exact own.edited g change head

end Quic.StreamTell.Registered
