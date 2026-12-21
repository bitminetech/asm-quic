import Proofs.QuicConnTellCanonical
import Proofs.QuicStreamFreePlan
import Proofs.QuicStreamTellReheap

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree (shape same_shape update advance_eq)
open Quic.StreamDropRx (heapAfterRelease release_preserves_other_block viewHeap view_read)

set_option maxHeartbeats 3000000

variable {m t u : Bytes} {n off : Nat} {a : Block}
    {h : Heap m n} {k : Heap t n} {y : Heap u n}
    {edit keep : Nat → Prop} {rs ss : List Nat}

/-- A visit can change designated fields and release blocks in sequence.
    Each block owned by a later visit retains its complete payload. -/
structure Transit {m t : Bytes} {n : Nat} (h : Heap m n) (k : Heap t n)
    (edit keep : Nat → Prop) (released : List Nat) : Prop where
  start : k.start = h.start
  topology : shape k = update n (shape h) released
  field : ∀ d w, (d+w ≤ heapUsedField ∨ (fixedBytes ≤ d ∧ d+w ≤ h.start)) →
    (∀ i, d ≤ i → i < d+w → ¬ edit i) → readLE t d w = readLE m d w
  pick : ∀ addr c, keep addr → allocatedBlock h addr = some c → allocatedBlock k addr = some c
  block : ∀ addr c, keep addr → allocatedBlock h addr = some c →
    ∀ d w, addr ≤ d → d+w+headerBytes ≤ addr+blockBytes c.order →
      readLE t d w = readLE m d w

theorem Transit.refl (h : Heap m n) : Transit h h edit keep [] :=
  ⟨rfl,rfl,fun _ _ _ _ => rfl,fun _ _ _ e => e,fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Transit.thenStep (first : Transit h k edit keep rs) (next : Transit k y edit keep ss) :
    Transit h y edit keep (rs ++ ss) := by
  refine ⟨next.start.trans first.start,?_,?_,?_,?_⟩
  · rw [next.topology,first.topology,update,update,update,List.foldl_append]
  · intro d w fit safe
    exact (next.field _ _ (by rw [first.start];exact fit) safe).trans (first.field _ _ fit safe)
  · exact fun addr c ok hit => next.pick addr c ok (first.pick addr c ok hit)
  · intro addr c ok hit d w lo hi
    exact (next.block addr c ok (first.pick addr c ok hit) _ _ lo hi).trans
      (first.block addr c ok hit _ _ lo hi)

theorem Transit.widen (e : Transit h k edit keep rs) {more fewer : Nat → Prop}
    (add : ∀ i, edit i → more i) (sub : ∀ i, fewer i → keep i) : Transit h k more fewer rs :=
  ⟨e.start,e.topology,fun d w fit ok => e.field d w fit (fun i lo hi bad => ok i lo hi (add i bad)),
    fun addr c ok => e.pick addr c (sub addr ok),fun addr c ok => e.block addr c (sub addr ok)⟩

theorem payloadBounds (hit : allocatedBlock h off = some a) {d w : Nat}
    (lo : off ≤ d) (hi : d+w+headerBytes ≤ off+blockBytes a.order) :
    h.start ≤ d ∧ d+w ≤ n := by
  obtain ⟨mem,_,eq⟩ := allocatedBlock_spec hit
  have := (h.headers a mem).2.2.2.1
  have := h.containsHeap
  unfold payloadOffset at eq
  omega

theorem transferPick (same : shape h = shape k) (hit : allocatedBlock h off = some a) :
    allocatedBlock k off = some a := by
  have eq := same_shape.mp same
  obtain ⟨mem,live,pos⟩ := allocatedBlock_spec hit
  have present : ∃ c, allocatedBlock k off = some c :=
    (StreamDropRx.allocations k).mpr ⟨a,(eq.blocks a).mp mem,live,by rw [← eq.start];exact pos⟩
  obtain ⟨c,found⟩ := present
  rw [eq.anchor hit found]
  exact found

theorem Transit.view (h : Heap m n) (k : Heap t n) (eq : ∀ i < n, t i = m i) :
    Transit h k edit keep [] := by
  have same := shapeOfBytes h k eq
  refine ⟨(same_shape.mp same).start.symm,same.symm,?_,fun _ _ _ hit => transferPick same hit,?_⟩
  · intro d w bound _
    apply view_read eq
    have := h.containsHeap
    unfold fixedBytes heapUsedField at *
    omega
  · intro addr c _ hit d w lo hi
    exact view_read eq (payloadBounds hit lo hi).2

theorem pickedAfter (pick : allocatedBlock h off = some a)
    {addr : Nat} {c : Block} (old : allocatedBlock h addr = some c) (different : addr ≠ off) :
    allocatedBlock (heapAfterRelease h pick) addr = some c := by
  obtain ⟨mem,_,ptr⟩ := allocatedBlock_spec old
  obtain ⟨d,found⟩ := (StreamDropRx.released_allocation h pick).mpr ⟨different,c,old⟩
  obtain ⟨now,alive,pos⟩ := allocatedBlock_spec found
  have member := ((StreamDropRx.released_allocated h.uniqueBlock
    (HeapFree.coalesce h (h.top-a.order) a.offset a.order) a d alive).mp now).1
  change addr = payloadOffset h.start d.offset at pos
  have eq := StreamFree.header_unique h member mem (by unfold payloadOffset at *;omega)
  rw [← eq]
  exact found

theorem Transit.release (pick : allocatedBlock h off = some a)
    (away : ¬ keep off) : Transit h (heapAfterRelease h pick) edit keep [off] := by
  refine ⟨rfl,(advance_eq pick).symm,?_,?_,?_⟩
  · intro d w fit _
    apply HeapFree.read_unchanged
    intro change hit
    rcases StreamDropRx.release_location h pick hit with small | ⟨_,_,_,large⟩
    · unfold HeapFree.WriteApart;omega
    · unfold StreamDropRx.InBlock at large
      have := h.containsHeap
      unfold HeapFree.WriteApart fixedBytes heapUsedField at *
      omega
  · intro addr c ok old
    exact pickedAfter pick old (by rintro rfl;contradiction)
  · intro addr c ok old d w lo hi
    obtain ⟨mem,live,pos⟩ := allocatedBlock_spec old
    have other : c ≠ a := by
      rintro rfl
      exact away ((pos.trans (allocatedBlock_spec pick).2.2.symm) ▸ ok)
    exact release_preserves_other_block h pick mem live other d w
      (by unfold payloadOffset at pos;omega)

end Quic.ConnTell.Registered
