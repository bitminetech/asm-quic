import Proofs.QuicStreamTellLoopReady
import Proofs.QuicStreamTellRetained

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

variable {initial : Bytes} {start : Nat} {top : StreamFree.Shape} {y : Segment}

def remaining (s : State) (x : Segment) (xs : List Segment) (n : Nat) : State :=
  {takeData s x n with queue := retain x n :: xs}

def remainder (b : Buffers) (m : Bytes) (q : Request) (s : State) (x : Segment) :=
  retained b (counted b m q s x) x (selectedSize q s x)

theorem Owned.apart (src : Owned h tx (x::xs)) (hy : y ∈ xs) :
    x.block+24+x.data.length ≤ y.block ∨ y.block+24+y.data.length ≤ x.block := by
  obtain ⟨a,hit,fit⟩ := src.owns x List.mem_cons_self
  obtain ⟨c,hit',fit'⟩ := src.owns y (List.mem_cons_of_mem _ hy)
  obtain ⟨mem,_,eq⟩ := allocatedBlock_spec hit
  obtain ⟨mem',_,eq'⟩ := allocatedBlock_spec hit'
  have sep : x.block ≠ y.block := by
    intro same
    have nd : (x.block :: xs.map Segment.block).Nodup := src.input.receive.distinct
    exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨y,hy,same.symm⟩)
  have diff : a ≠ c := by intro same;subst c;exact sep (eq.trans eq'.symm)
  have := HeapFree.blocks_apart h mem mem' diff
  unfold payloadOffset at eq eq'
  omega

theorem Edits.tailBytes (e : Edits b m t) (g : Geometry p b) {i : Nat}
    (lo : b.layout.stream+352 ≤ i) (hi : i < b.extent) :
    localBytes b t i = localBytes b m i := by
  have := g.slot
  have := g.conn
  exact e _ hi (by unfold Editable;omega)

theorem SegmentAt.frame (src : SegmentAt m y)
    (same : ∀ i, y.block+8 ≤ i → i < y.block+24+y.data.length → t i = m i) : SegmentAt t y := by
  refine ⟨?_,?_,src.payload.keep (fun _ lo hi => same _ (by omega) hi)⟩
  · rw [← src.offset]
    exact readLE_agree (fun _ hi => same _ (by omega) (by omega))
  · rw [← src.size]
    exact readLE_agree (fun _ hi => same _ (by omega) (by omega))

theorem LoopReady.remaining (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (queue : s.queue = x::xs) (enough : 40 ≤ room q s)
    (lt : selectedSize q s x < x.data.length) :
    let out := Registered.remaining s x xs (selectedSize q s x)
    Snapshot b (remainder b m q s x) q out ∧ Front b (remainder b m q s x) out := by
  intro out
  obtain ⟨h,src,_⟩ := ok.arena
  have own : Owned h tx (x::xs) := queue ▸ src
  have hit : x ∈ s.queue := by rw [queue];exact List.mem_cons_self
  have span := src.span hit
  have lo := span.afterSlot
  have hi := span.fits
  obtain ⟨positive,fit⟩ := ok.valid.extent _ hit
  have edit := Edits.counted g ok.list enough positive
  have countedData := ok.fields.counted g ok.list enough positive
  have before (i : Nat) (bound : i < x.block+8) :
      localBytes b (remainder b m q s x) i = localBytes b (counted b m q s x) i :=
    span.retainOutside g lt (.inl (by omega))
  have post : Snapshot b (remainder b m q s x) q out := by
    refine (countedData.transport (t := remainder b m q s x) g ?_).restate rfl rfl rfl rfl
    intro d w bound
    have := g.conn
    have := g.slot
    have := g.fixed
    unfold heapUsedField at bound
    exact readLE_agree (fun _ hj => before _ (by omega))
  refine ⟨post,?_,post.cursor,?_,?_⟩
  · have old := own.input.receive.head
    refine Eq.trans ?_ old
    apply readLE_agree
    intro j hj
    change localBytes b _ (b.layout.stream+304+j) = localBytes b _ (b.layout.stream+304+j)
    rw [before _ (by omega)]
    have ready := ok.list.source.dataReady ok.list.aligned enough x.data.length
    have em := ready.dataFrame g q x (selectedBounds enough positive).1
    have := g.conn
    have := g.slot
    have ca : (b.connection+2144).toNat = b.arena.toNat+(b.layout.conn+2144) :=
      g.connAddr (d := 2144) (by decide)
    have sa : (b.stream+312).toNat = b.arena.toNat+(b.layout.stream+312) :=
      g.streamAddr (d := 312) (by decide)
    refine Eq.trans ?_ (em.localView g (b.layout.stream+304+j) (by omega))
    dsimp only [counted,counters,localBytes,written,HeapAlloc.Write.apply,selectedSize]
    rw [if_neg (by simp only [ca];omega),if_neg (by simp only [sa];omega)]
  · intro z hz
    change z ∈ retain x _ :: xs at hz
    rcases List.mem_cons.mp hz with rfl|tail
    · refine ⟨span.afterSlot,?_,span.aligned⟩
      simp only [retain,List.length_drop];omega
    · exact own.span (List.mem_cons_of_mem _ tail)
  · intro z hz
    change z ∈ retain x _ :: xs at hz
    rcases List.mem_cons.mp hz with rfl|tail
    · have current : SegmentAt (localBytes b (counted b m q s x)) x :=
        (src.contents x hit).frame (fun i low high => edit.tailBytes g (by omega) (by omega))
      exact current.retain g span lt (by have := s.credit.stream.advertised.isLt;omega)
    · have disjoint := own.apart tail
      have zspan := own.span (List.mem_cons_of_mem _ tail)
      have := zspan.fits
      have := zspan.afterSlot
      apply (own.contents z (List.mem_cons_of_mem _ tail)).frame
      intro i low high
      exact (span.retainOutside g lt (by omega)).trans (edit.tailBytes g (by omega) (by omega))

end Quic.StreamTell.Registered
