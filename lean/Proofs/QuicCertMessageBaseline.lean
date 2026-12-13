import Expected.QuicCertMessageBaseline
import Proofs.QuicCertMessageReference

namespace Quic.CertMessage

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

theorem status_success (k : Public) :
    successful k ↔ 0 < k.count ∧ k.count ≤ maxCertificate ∧ k.count ≤ k.sourceExtent ∧
      k.destinationOffset ≤ k.destinationExtent ∧ size k ≤ k.destinationExtent - k.destinationOffset := by
  unfold successful expectedStatus status size
  split
  · omega
  · split <;> omega

theorem status_small (k : Public) :
    BitVec.ofNat 64 (expectedStatus k) = 1 ↔
      0 < k.count ∧ k.count ≤ maxCertificate ∧ k.count ≤ k.sourceExtent ∧
      k.destinationOffset ≤ k.destinationExtent ∧ k.destinationExtent - k.destinationOffset < size k := by
  unfold expectedStatus status size
  split
  · rename_i h
    rw [iff_false_left (show ¬ (BitVec.ofNat 64 2 = 1) by decide)]
    omega
  · split
    · rw [iff_true_left (show BitVec.ofNat 64 1 = 1 by decide)]
      omega
    · rw [iff_false_left (show ¬ (BitVec.ofNat 64 0 = 1) by decide)]
      omega

theorem nonzero_of_failure (k : Public) (h : ¬ successful k) :
    BitVec.ofNat 64 (expectedStatus k) ≠ 0 := by
  unfold successful expectedStatus status at h
  unfold expectedStatus status
  split
  · decide
  · split
    · decide
    · rename_i b
      exact (h (by simp [*])).elim

theorem output_nat (geom : Geometry p n k) (ok : successful k) :
    (output k).toNat = k.dst.toNat + k.destinationOffset := by
  have f := (status_success k).mp ok
  exact offset_nat geom.validDst (by
    have h := f.2.2.2.1
    have h' := f.2.2.2.2
    unfold size messageSize at h'
    omega)

theorem input_size (ok : successful k) : (inputRegion k).size = k.count := if_pos ok

theorem output_size (ok : successful k) : (outputRegion k).size = size k := if_pos ok

theorem input_valid (geom : Geometry p n k) (ok : successful k) : (inputRegion k).Valid := by
  have whole := geom.validReads (srcRegion k) (by simp [reads])
  have fit := ((status_success k).mp ok).2.2.1
  rw [show (inputRegion k) = ⟨k.src, k.count⟩ by simp [inputRegion, input, ok]]
  change k.src.toNat + k.sourceExtent ≤ 2 ^ 64 at whole
  change k.src.toNat + k.count ≤ 2 ^ 64
  omega

theorem output_valid (geom : Geometry p n k) (ok : successful k) : (outputRegion k).Valid := by
  have whole := geom.validDst
  have f := (status_success k).mp ok
  have off := f.2.2.2.1
  have fit := f.2.2.2.2
  change k.dst.toNat + k.destinationExtent ≤ 2 ^ 64 at whole
  change (output k).toNat + (outputRegion k).size ≤ 2 ^ 64
  rw [output_nat geom ok, output_size ok]
  omega

theorem input_contains (ok : successful k) {a : Address} (ha : (inputRegion k).Contains a) :
    (srcRegion k).Contains a := by
  have fit := ((status_success k).mp ok).2.2.1
  change k.src.toNat ≤ a.toNat ∧ a.toNat < k.src.toNat + (inputRegion k).size at ha
  rw [input_size ok] at ha
  change k.src.toNat ≤ a.toNat ∧ a.toNat < k.src.toNat + k.sourceExtent
  omega

theorem output_contains (geom : Geometry p n k) (ok : successful k)
    {a : Address} (ha : (outputRegion k).Contains a) : (dstRegion k).Contains a := by
  have f := (status_success k).mp ok
  have off := f.2.2.2.1
  have fit := f.2.2.2.2
  change (output k).toNat ≤ a.toNat ∧ a.toNat < (output k).toNat + (outputRegion k).size at ha
  rw [output_nat geom ok, output_size ok] at ha
  change k.dst.toNat ≤ a.toNat ∧ a.toNat < k.dst.toNat + k.destinationExtent
  omega

theorem content_length (m : Model p) (k : Public) (s : m.State) (ok : successful k) :
    (content m k s).length = k.count := by simp [content, snapshot_length, input_size ok]

theorem expectedStatus_cases (k : Public) :
    expectedStatus k = 0 ∨ expectedStatus k = 1 ∨ expectedStatus k = 2 := by
  unfold expectedStatus status
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem snapshot_split (read : Address → Byte) (base : Address) (a b : Nat) :
    snapshot read base (a + b) =
      snapshot read base a ++ snapshot read (atOffset base a) b := by
  apply List.ext_getElem
  · rw [List.length_append, snapshot_length, snapshot_length, snapshot_length]
  · intro i hi hj
    have top : i < a + b := by simpa only [snapshot_length] using hi
    rw [snapshot_item]
    by_cases first : i < a
    · rw [List.getElem_append_left (by simpa only [snapshot_length] using first), snapshot_item]
    · have k : i - a < b := by omega
      have left : (snapshot read base a).length ≤ i := by simp [snapshot_length]; omega
      rw [List.getElem_append_right left, snapshot_item, snapshot_length, offset_add]
      rw [Nat.add_sub_of_le (show a ≤ i by omega)]

theorem snapshot_eq_of_bytes (a b : Address) (n : Nat) (read read' : Address → Byte)
    (same : ∀ i < n, read (atOffset a i) = read' (atOffset b i)) :
    snapshot read a n = snapshot read' b n := by
  apply List.ext_getElem
  · simp only [snapshot_length]
  · intro i hi _
    rw [snapshot_item, snapshot_item, same i (by simpa only [snapshot_length] using hi)]

theorem output_of_chunks {m : Model p} (k : Public) (s t : m.State) (ok : successful k)
    (written : m.word t k.written = BitVec.ofNat 64 (size k))
    (head : snapshot (m.byte t) (output k) 11 = header k.count)
    (body : snapshot (m.byte t) (atOffset (output k) 11) k.count = content m k s)
    (tail : snapshot (m.byte t) (atOffset (output k) (11 + k.count)) 2 = [0, 0]) :
    OutputAgrees m k s t := by
  intro _
  refine ⟨written, ?_⟩
  have sizeEq : size k = 11 + k.count + 2 := by unfold size messageSize; omega
  have bounds := (status_success k).mp ok
  have len := content_length m k s ok
  rw [wireAgrees (content m k s) (by simpa only [len] using bounds.1)
    (by simpa only [len] using bounds.2.1), sizeEq, snapshot_split, snapshot_split, head, body, tail]
  simp [encoded, len]

structure Facts {p} (m : Model p) (l : Load p) (s : m.State)
    (es : List Access) (t : m.State) : Prop where
  status : m.status t = BitVec.ofNat 64 (expectedStatus (m.key l s))
  output : OutputAgrees m (m.key l s) s t
  frame : Frame m (m.key l s) s t
  abi : m.abi l s t
  borrowed : Borrowed p m.image.length (m.key l s) (m.outside s)
  safe : ∀ e ∈ es, Safe p m.image.length (m.key l s) e
  size : es.length ≤ workBound p (m.key l s).count
  ordinary : ∀ e ∈ es, m.ordinary l.actualEntry e
  rollback : m.status t ≠ 0 → m.byte t = m.byte s
  commits : m.status t ≠ 0 → ∀ e ∈ es, e.write = none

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
    exact status_small _
  have output : Across m fun l s _ t => OutputAgrees m (m.key l s) s t :=
    fun l s es t hs hr => (allRuns l s es t hs hr).output
  have independent : Independent m := by
    intro l l' s s' es es' t t' hs hs' hr hr'
    dsimp only
    intro keyEq sameContent
    refine ⟨by rw [status l s es t hs hr, status l' s' es' t' hs' hr', keyEq], ?_⟩
    intro success
    obtain ⟨cnt, bytes⟩ := output l s es t hs hr success
    obtain ⟨cnt', bytes'⟩ := output l' s' es' t' hs' hr' (keyEq ▸ success)
    refine ⟨cnt.trans (Eq.trans ?_ cnt'.symm), ?_⟩
    · rw [keyEq]
    rw [sameContent] at bytes
    exact Except.ok.inj (bytes.symm.trans bytes')
  have rollback : (requirements m).rollback :=
    fun l s es t hs hr => (allRuns l s es t hs hr).rollback
  have commits : (requirements m).commitPropagation :=
    fun l s es t hs hr => (allRuns l s es t hs hr).commits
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
  exact ⟨status, sufficient, ⟨wireAgrees, output⟩, independent, rollback, commits, footprint,
    ⟨footprint, interactions⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, interactions, interactions,
    interactions, interactions, interactions, ⟨loading, abi⟩, ⟨footprint, interactions⟩, interactions,
    ⟨existsRun, bounded⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, disclosed, paired, paired,
    timing, disclosed, timing, interactions, ⟨rollback, interactions⟩, interactions, interactions⟩

end Quic.CertMessage
