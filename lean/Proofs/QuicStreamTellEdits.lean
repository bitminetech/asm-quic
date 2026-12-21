import Proofs.QuicStreamTellDetach
import Proofs.QuicStreamFreeShape

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

/-- The caller can update stream flags, counters and receive head, plus
    connection credit and peer counters. All offsets are arena-relative. -/
def Editable (b : Buffers) (i : Nat) : Prop :=
  (b.layout.stream+32 ≤ i ∧ i < b.layout.stream+72) ∨
  (b.layout.stream+304 ≤ i ∧ i < b.layout.stream+352) ∨
  (b.layout.conn+72 ≤ i ∧ i < b.layout.conn+80) ∨
  (b.layout.conn+2128 ≤ i ∧ i < b.layout.conn+2184)

def Edits (b : Buffers) (m t : Bytes) :=
  ∀ i < b.extent, ¬ Editable b i → localBytes b t i = localBytes b m i

theorem Edits.same (b : Buffers) (m : Bytes) : Edits b m m := fun _ _ _ => rfl

theorem Edits.trans (one : Edits b m t) (two : Edits b t u) : Edits b m u :=
  fun i hi miss => (two i hi miss).trans (one i hi miss)

theorem Emission.edits {count size : Nat} (em : Emission b m t count size)
    (g : Geometry p b) : Edits b m t := by
  intro i hi _
  have addr : (b.arena + BitVec.ofNat 64 i).toNat = b.arena.toNat+i :=
    HeapAlloc.Registered.offset_nat g.state (w := 1) hi (by decide)
  have eq := em.state g (b.arena + BitVec.ofNat 64 i)
    (by simp only [Region.Contains,Buffers.state,addr];omega)
  rwa [addr] at eq

theorem Edits.store (e : Edits b m t) {v : Address} {d : Nat}
    (addr : v.toNat = b.arena.toNat+d)
    (ok : ∀ i, d ≤ i → i < d+8 → Editable b i) (w : Address) :
    Edits b m (written t v w) := by
  intro i hi miss
  refine Eq.trans ?_ (e i hi miss)
  exact if_neg (by simp only [addr];intro h;exact miss (ok i (by omega) (by omega)))

theorem Geometry.streamAddr (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 352) :
    (b.stream + BitVec.ofNat 64 d).toNat = b.arena.toNat+(b.layout.stream+d) := by
  rw [HeapAlloc.Registered.offset_nat (StreamFree.Registered.subvalid g.state g.streamInside)
    (w := 8) fit (by decide),g.stream_nat,Nat.add_assoc]

theorem Geometry.connAddr (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 2520) :
    (b.connection + BitVec.ofNat 64 d).toNat = b.arena.toNat+(b.layout.conn+d) := by
  rw [HeapAlloc.Registered.offset_nat (StreamFree.Registered.subvalid g.state g.connInside)
    (w := 8) fit (by decide),g.connection_nat,Nat.add_assoc]

theorem Edits.opened (g : Geometry p b) (ready : ListReady b m s.count 40) (q : Request) :
    Edits b m (Registered.opened b m q s.count (flags s)) :=
  ((ready.taggedFrame g q).edits g).store (g.streamAddr (d := 48) (by decide))
    (fun _ lo hi => .inl (by omega)) _

theorem Edits.counted {initial : Bytes} {start : Nat} (g : Geometry p b)
    (lst : PublishedList b initial m start q s) (enough : 40 ≤ room q s)
    (positive : 0 < x.data.length) : Edits b m (Registered.counted b m q s x) := by
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have em := ready.dataFrame g q x (selectedBounds enough positive).1
  unfold Registered.counted counters
  exact ((em.edits g).store (g.streamAddr (d := 312) (by decide))
    (fun _ lo hi => .inr (.inl (by omega))) _).store (g.connAddr (d := 2144) (by decide))
      (fun _ lo hi => .inr (.inr (.inr (by omega)))) _

theorem Edits.detached {initial : Bytes} {start : Nat} (g : Geometry p b)
    (lst : PublishedList b initial m start q s) (enough : 40 ≤ room q s)
    (positive : 0 < x.data.length) (xs : List Segment) :
    Edits b m (Registered.detached b m q s x xs) :=
  (Edits.counted g lst enough positive).store (g.streamAddr (d := 304) (by decide))
    (fun _ lo hi => .inr (.inl (by omega))) _

theorem Edits.read (e : Edits b m t) {d w : Nat} (fit : d+w ≤ b.extent)
    (outside : ∀ i, d ≤ i → i < d+w → ¬ Editable b i) :
    readLE (localBytes b t) d w = readLE (localBytes b m) d w :=
  readLE_agree (fun j hj => e _ (by omega) (outside _ (by omega) (by omega)))

theorem Edits.heapRead (e : Edits b m t) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start) {d w : Nat} (fit : d+w ≤ b.extent)
    (outside : d+w ≤ fixedBytes ∨ h.start ≤ d) :
    readLE (localBytes b t) d w = readLE (localBytes b m) d w := by
  have := g.fixed
  have := g.conn
  have := g.slot
  unfold fixedBytes at outside
  exact e.read fit (by unfold Editable;intros;omega)

end Quic.StreamTell.Registered
