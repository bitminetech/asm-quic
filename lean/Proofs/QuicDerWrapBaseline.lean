import Expected.QuicDerWrapBaseline

namespace Quic.DerWrap

open Quic.Baseline
open Quic.Put24.Contract (Load LoadPreserved)

theorem offset_add (b : Address) (i j : Nat) :
    atOffset (atOffset b i) j = atOffset b (i + j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem offset_nat (valid : (Region.mk b n).Valid) (inside : i < n) :
    (atOffset b i).toNat = b.toNat + i := by
  have bound : b.toNat + i < 2 ^ 64 := by
    simp only [Region.Valid] at valid
    omega
  have small : i < 2 ^ 64 := by omega
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bound]

theorem inside_offset {r : Region} (valid : r.Valid) (inside : i < r.size) :
    r.Contains (atOffset r.base i) := by
  have nat := offset_nat valid inside
  unfold Region.Contains
  rw [nat]
  omega

theorem at_offset_of_inside {r : Region} (valid : r.Valid) (inside : r.Contains a) :
    ∃ i < r.size, a = atOffset r.base i := by
  let i := a.toNat - r.base.toNat
  have small : i < r.size := by
    unfold Region.Contains at inside
    omega
  refine ⟨i, small, BitVec.eq_of_toNat_eq ?_⟩
  rw [offset_nat valid small]
  unfold Region.Contains at inside
  omega

theorem offset_unique {r : Region} (valid : r.Valid) (hi : i < r.size) (hj : j < r.size)
    (same : atOffset r.base i = atOffset r.base j) : i = j := by
  have eq := congrArg BitVec.toNat same
  rw [offset_nat valid hi, offset_nat valid hj] at eq
  omega

theorem within_offset {r : Region} (h : r.Valid) (hi : i < r.size) (hw : i + w ≤ r.size) :
    Within r (atOffset r.base i) w := by
  unfold Within
  rw [offset_nat h hi]
  omega

theorem snapshot_length (read : Address → Byte) (base : Address) (count : Nat) :
    (snapshot read base count).length = count := by simp [snapshot]

theorem snapshot_item (read : Address → Byte) (base : Address) (count : Nat) (i : Nat)
    (hi : i < (snapshot read base count).length) :
    (snapshot read base count)[i] = UInt8.ofBitVec (read (atOffset base i)) := by
  simp [snapshot]

theorem headerSize_pos (n : Nat) : 0 < headerSize n := by
  unfold headerSize
  split
  · decide
  · split <;> decide

theorem input_nat (h : Geometry p n k) : (input k).toNat = k.src.toNat + k.sourceOffset := by
  have small : k.sourceOffset < 2 ^ 64 := by have := h.sourceAddress; omega
  simp [input, atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h.sourceAddress]

theorem output_nat (h : Geometry p n k) : (output k).toNat = k.dst.toNat + k.destinationOffset := by
  have pos := headerSize_pos k.count
  exact offset_nat h.validDst (show k.destinationOffset < k.destinationExtent from by
    have fit := h.destinationFits
    unfold size at fit
    omega)

theorem input_valid (h : Geometry p n k) : (inputRegion k).Valid := by
  have hv := h.validReads (srcRegion k) (by simp [reads])
  change k.src.toNat + k.sourceExtent ≤ 2 ^ 64 at hv
  change (input k).toNat + k.count ≤ 2 ^ 64
  rw [input_nat h]
  have hf := h.sourceFits
  omega

theorem output_valid (h : Geometry p n k) : (outputRegion k).Valid := by
  have hv := h.validDst
  change k.dst.toNat + k.destinationExtent ≤ 2 ^ 64 at hv
  change (output k).toNat + size k ≤ 2 ^ 64
  rw [output_nat h]
  have hf := h.destinationFits
  omega

theorem input_contains (h : Geometry p n k) {a : Address} (ha : (inputRegion k).Contains a) :
    (srcRegion k).Contains a := by
  change (input k).toNat ≤ a.toNat ∧ a.toNat < (input k).toNat + k.count at ha
  rw [input_nat h] at ha
  change k.src.toNat ≤ a.toNat ∧ a.toNat < k.src.toNat + k.sourceExtent
  have hf := h.sourceFits
  omega

theorem output_contains (h : Geometry p n k) {a : Address} (ha : (outputRegion k).Contains a) :
    (dstRegion k).Contains a := by
  change (output k).toNat ≤ a.toNat ∧ a.toNat < (output k).toNat + size k at ha
  rw [output_nat h] at ha
  change k.dst.toNat ≤ a.toNat ∧ a.toNat < k.dst.toNat + k.destinationExtent
  have hf := h.destinationFits
  omega

@[simp] theorem content_length (m : Model p) (k : Public) (s : m.State) :
    (content m k s).length = k.count := snapshot_length ..

theorem output_of_bytes {p} {m : Model p} (k : Public) (s t : m.State)
    (written : m.word t k.written = BitVec.ofNat 64 (size k))
    (head : snapshot (m.byte t) (output k) (headerSize k.count) = header (tag m k s) k.count)
    (payload : ∀ i < k.count, m.byte t (atOffset (output k) (headerSize k.count + i)) =
      m.byte s (atOffset (input k) i)) : OutputAgrees m k s t := by
  refine ⟨written, ?_⟩
  unfold reference
  rw [content_length, ← head]
  apply List.ext_getElem
  · simp [snapshot_length, size]
  · intro i hi hj
    rw [snapshot_item]
    by_cases h : i < headerSize k.count
    · rw [List.getElem_append_left (by simpa [snapshot_length] using h), snapshot_item]
    · have hi' : i < size k := by simpa only [snapshot_length] using hi
      rw [List.getElem_append_right (by simpa [snapshot_length] using Nat.le_of_not_gt h)]
      have fit : i - headerSize k.count < k.count := by unfold size at hi'; omega
      have idx : i - (snapshot (m.byte t) (output k) (headerSize k.count)).length <
          (snapshot (m.byte s) (input k) k.count).length := by simpa only [snapshot_length] using fit
      change UInt8.ofBitVec (m.byte t (atOffset (output k) i)) =
        (snapshot (m.byte s) (input k) k.count)[i -
          (snapshot (m.byte t) (output k) (headerSize k.count)).length]'idx
      rw [snapshot_item, snapshot_length]
      rw [← payload _ fit, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

structure Facts {p} (m : Model p) (l : Load p) (s : m.State)
    (es : List Access) (t : m.State) : Prop where
  status : m.status t = 0
  output : OutputAgrees m (m.key l s) s t
  frame : Frame m (m.key l s) s t
  abi : m.abi l s t
  borrowed : Borrowed p m.image.length (m.key l s) (m.outside s)
  safe : ∀ e ∈ es, Safe p m.image.length (m.key l s) e
  size : es.length ≤ workBound p (m.key l s).count
  ordinary : ∀ e ∈ es, m.ordinary l.actualEntry e

theorem completed {p} (m : Model p)
    (loading : LoadPreserved p)
    (existsRun : ∀ l s, m.entry l s → ∃ es t, m.run l s es t)
    (allRuns : Across m (Facts m))
    (paired : Pair m Eq) : Baseline.Equal (requirements m) := by
  have status : (requirements m).referenceStatus :=
    fun l s es t hs hr => (allRuns l s es t hs hr).status
  have sufficient : (requirements m).sufficientCapacity := by
    intro l s es t hs hr
    rw [status l s es t hs hr]
    decide
  have output : Across m fun l s _ t => OutputAgrees m (m.key l s) s t :=
    fun l s es t hs hr => (allRuns l s es t hs hr).output
  have independent : Independent m := by
    intro l l' s s' es es' t t' hs hs' hr hr'
    dsimp only
    intro sameContent sameTag
    have n : (m.key l s).count = (m.key l' s').count := by
      have h := congrArg List.length sameContent
      simpa only [content_length] using h
    obtain ⟨count, bytes⟩ := output l s es t hs hr
    obtain ⟨count', bytes'⟩ := output l' s' es' t' hs' hr'
    refine ⟨count.trans (Eq.trans ?_ count'.symm), bytes.trans (Eq.trans ?_ bytes'.symm)⟩
    · simp [size, n]
    · rw [sameTag, sameContent]
  have rollback : (requirements m).rollback :=
    fun l s es t hs hr h => (h (status l s es t hs hr)).elim
  have footprint : (requirements m).memoryBounds := fun l s es t hs hr =>
    let f := allRuns l s es t hs hr
    ⟨f.borrowed, f.frame, f.safe⟩
  have abi := fun l s es t hs hr => (allRuns l s es t hs hr).abi
  have bounded := fun l s es t hs hr => (allRuns l s es t hs hr).size
  have disclosed : (requirements m).permittedDisclosure := fun l s es t hs hr =>
    let f := allRuns l s es t hs hr
    ⟨f.status, f.output, f.frame⟩
  have timing : ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum := by
    intro charge l l' s s' es es' t t' hs hs' hr hr' hk
    rw [paired l l' s s' es es' t t' hs hs' hr hr' hk]
  have interactions := fun l s es t hs hr => (allRuns l s es t hs hr).ordinary
  exact ⟨status, sufficient, ⟨headerAgrees, output⟩, independent, rollback, status, footprint,
    ⟨footprint, interactions⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, interactions, interactions,
    interactions, interactions, interactions, ⟨loading, abi⟩, ⟨footprint, interactions⟩, interactions,
    ⟨existsRun, bounded⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, disclosed, paired, paired,
    timing, disclosed, timing, interactions, ⟨rollback, interactions⟩, interactions, interactions⟩

end Quic.DerWrap
