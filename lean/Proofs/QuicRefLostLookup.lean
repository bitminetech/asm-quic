import Proofs.QuicRefLostFields
import Proofs.QuicRefStreamLayout
import Proofs.QuicStreamDropRxWords

namespace Quic.RefLost.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.RefAcked (slotWords lookup)
open Quic.RangesAdd (readWord)
open Quic.StreamDropRx (readLE_succ readLE_bound)

/-- Only the path through the table and the resulting slot offset are
    exposed to the wrapper. In particular an out-of-table miss never
    requires the machine to read the out-of-range slot. -/
def query (m : Bytes) (off : Address) : RefStream.Registered.Input :=
  let table := readWord m 928
  let index := BitVec.ofNat 32 (readLE m (off.toNat+4) 4)
  let slot := RefStream.selected table index
  ⟨off,table,readWord m 936,index,(slotWords m slot).1,
    BitVec.ofNat 16 (readLE m slot.toNat 2),BitVec.ofNat 16 (readLE m (off.toNat+2) 2)⟩

theorem lowGeneration (m : Bytes) (i : Nat) :
    (BitVec.ofNat 32 (readLE m i 4)).setWidth 16 = BitVec.ofNat 16 (readLE m i 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    readLE_succ m i 3,readLE_succ m (i+1) 2,readLE_succ m i 1,
    readLE_succ m (i+1) 0]
  have empty : readLE m (i+1+1) 0 = 0 := rfl
  rw [empty]
  omega

theorem lookup_path (m : Bytes) (off : Address) :
    lookup m off.toNat =
      if (query m off).path = .live then (query m off).slotOffset else 0 := by
  unfold lookup
  rw [RefStream.result_of_path]
  simp only [slotWords,lowGeneration,query,RefStream.Registered.Input.path,
    RefStream.Registered.Input.slotOffset]

/-- Equality of the fields actually consumed by the lookup. -/
structure Corresponds (x y : RefStream.Registered.Input) : Prop where
  offset : x.refOffset = y.refOffset
  table : x.table = y.table
  count : x.count = y.count
  index : x.index = y.index
  used : x.index.toNat < x.count.toNat → x.used = y.used
  generation : x.index.toNat < x.count.toNat → x.used ≠ 0 → x.generation = y.generation
  refGeneration : x.refGeneration = y.refGeneration

theorem Corresponds.slot {x y : RefStream.Registered.Input} (h : Corresponds x y) :
    x.slotOffset = y.slotOffset := by
  simp only [RefStream.Registered.Input.slotOffset,h.table,h.index]

theorem Corresponds.path {x y : RefStream.Registered.Input} (h : Corresponds x y) :
    x.path = y.path := by
  unfold RefStream.Registered.Input.path RefStream.path
  by_cases idx : x.index.toNat < x.count.toNat
  · by_cases unused : x.used = 0
    · simp only [← h.index,← h.count,idx,if_true,← h.used idx,unused]
    · rw [← h.index,← h.count,← h.used idx,← h.generation idx unused,← h.refGeneration]
  · simp only [← h.index,← h.count,if_neg idx]

theorem Corresponds.word {x : RefStream.Registered.Input} {m : Bytes} {off : Address}
    (h : Corresponds x (query m off)) : x.word = lookup m off.toNat := by
  rw [lookup_path,← h.path,← h.slot]
  unfold RefStream.Registered.Input.word
  rw [RefStream.result_of_path]
  have low : (x.generation.setWidth 32).setWidth 16 = x.generation := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.generation.isLt
    omega
  simp only [RefStream.Registered.Input.path,RefStream.Registered.Input.slotOffset,low]

variable {m : Bytes} {p : Buffers}

def Input.key (_q : Input m p) := query (stateBytes m p) (refOffset m p)

theorem Input.header (q : Input m p) : 1480 ≤ p.extent := by
  have bound := q.conn_fit
  omega

theorem Input.slot_fit (q : Input m p) (valid : q.key.index.toNat < q.key.count.toNat) :
    q.key.slotOffset.toNat + 352 ≤ p.extent ∧
    0 < q.key.slotOffset.toNat ∧ q.key.slotOffset.toNat % 8 = 0 := by
  obtain ⟨pos,fit,low,_⟩ := RefStream.selected_fits q.layout q.key.index valid
  have tab := q.layout.tablePosition
  unfold StreamAt.tableOffset at tab
  change q.key.slotOffset.toNat = _ at pos
  change q.key.slotOffset.toNat + 352 ≤ q.layout.stateSize at fit
  rw [q.extent] at fit
  exact ⟨fit,low,by omega⟩

theorem Input.live (q : Input m p) (hit : lookup (stateBytes m p) (refOffset m p).toNat ≠ 0) :
    let r := lookup (stateBytes m p) (refOffset m p).toNat
    r.toNat + 352 ≤ p.extent ∧ 0 < r.toNat ∧ r.toNat % 8 = 0 := by
  have value : lookup (stateBytes m p) (refOffset m p).toNat =
      if q.key.path = .live then q.key.slotOffset else 0 := lookup_path _ _
  rw [value] at hit ⊢
  by_cases k : q.key.path = .live
  · rw [if_pos k]
    apply q.slot_fit
    by_cases valid : q.key.index.toNat < q.key.count.toNat
    · exact valid
    · simp [RefStream.Registered.Input.path,RefStream.path,valid] at k
  · rw [if_neg k] at hit
    exact False.elim (hit rfl)

end Quic.RefLost.Registered
