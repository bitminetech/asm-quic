import Expected.QuicAppendInLeafBaseline
import Proofs.QuicTlsAppendReference

namespace Quic.AppendIn.Leaf

open Quic.Baseline
open Quic.TlsAppend (storedAgrees)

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

theorem at_dst (k : Public) (i : Nat) :
    atOffset (dst k) i = atOffset k.state (8 + k.used + i) := offset_add ..

theorem capacity_sum (h : fits used count) : used + count ≤ capacity := by
  obtain ⟨hu,hc⟩ := h
  omega

theorem dst_valid (h : (stateRegion k).Valid) (room : fits k.used k.count) (pos : 0 < k.count) :
    (destination k).Valid := by
  have total := capacity_sum room
  have start := offset_nat h (show 8 + k.used < 8 + capacity from by omega)
  change k.state.toNat + (8 + capacity) ≤ 2 ^ 64 at h
  change (dst k).toNat + k.count ≤ 2 ^ 64
  rw [show (dst k).toNat = k.state.toNat + (8 + k.used) from start]
  omega

theorem destination_inside (h : (stateRegion k).Valid) (room : fits k.used k.count)
    (hi : i < k.count) : (stateRegion k).Contains (atOffset (dst k) i) := by
  have total := capacity_sum room
  rw [at_dst]
  apply inside_offset h
  change 8 + k.used + i < 8 + capacity
  omega

theorem within_offset {r : Region} (h : r.Valid) (hi : i < r.size) (hw : i + w ≤ r.size) :
    Within r (atOffset r.base i) w := by
  unfold Within
  rw [offset_nat h hi]
  omega

theorem offsetOutsideCount (h : (stateRegion k).Valid) (i : Nat) (hi : i < capacity) :
    ¬ (countRegion k).Contains (atOffset (atOffset k.state 8) i) := by
  rw [offset_add]
  have addr := offset_nat h (show 8 + i < 8 + capacity by omega)
  change ¬ (k.state.toNat ≤ (atOffset k.state (8 + i)).toNat ∧
    (atOffset k.state (8 + i)).toNat < k.state.toNat + 8)
  rw [addr]
  omega

theorem noOtherDestination (h : (stateRegion k).Valid) (room : fits k.used k.count)
    (hi : i < capacity) (outside : ¬ (k.used ≤ i ∧ i < k.used + k.count)) :
    ¬ (destination k).Contains (atOffset (atOffset k.state 8) i) := by
  intro inside
  have pos : 0 < k.count := by
    have h := inside
    change (dst k).toNat ≤ _ ∧ _ < (dst k).toNat + k.count at h
    omega
  have dvalid := dst_valid h room pos
  obtain ⟨j,hj,same⟩ := at_offset_of_inside dvalid inside
  change atOffset (atOffset k.state 8) i = atOffset (dst k) j at same
  rw [offset_add, at_dst] at same
  have total := capacity_sum room
  have equ : 8 + i = 8 + k.used + j := offset_unique h (by change 8+i < 8+capacity; omega)
    (by change 8+k.used+j < 8+capacity; change j < k.count at hj; omega) same
  apply outside
  change j < k.count at hj
  omega

theorem snapshot_length (read : Address → Byte) (base : Address) (count : Nat) :
    (snapshot read base count).length = count := by simp [snapshot]

theorem snapshot_item (read : Address → Byte) (base : Address) (count : Nat) (i : Nat)
    (hi : i < (snapshot read base count).length) :
    (snapshot read base count)[i] = UInt8.ofBitVec (read (atOffset base i)) := by
  simp [snapshot]

theorem snapshot_append (read before : Address → Byte) (p src : Address) (used n : Nat)
    (room : fits used n)
    (agree : ∀ i < capacity,
      read (atOffset p i) = if used ≤ i ∧ i < used + n then before (atOffset src (i - used))
        else before (atOffset p i)) :
    snapshot read p capacity = (snapshot before p capacity).take used ++ snapshot before src n ++
      (snapshot before p capacity).drop (used+n) := by
  have total := capacity_sum room
  have first := room.1
  have lengths : ((snapshot before p capacity).take used).length = used := by
    simp [snapshot_length, Nat.min_eq_left first]
  have prefLen : ((snapshot before p capacity).take used ++ snapshot before src n).length = used + n := by
    rw [List.length_append, lengths, snapshot_length]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_drop, snapshot_length, lengths]
    omega
  · intro i hi hi'
    rw [snapshot_item, agree i (by simpa only [snapshot_length] using hi)]
    by_cases h : i < used
    · have inside : i < ((snapshot before p capacity).take used ++ snapshot before src n).length := by
        rw [prefLen]; omega
      have within : i < ((snapshot before p capacity).take used).length := by rw [lengths]; exact h
      rw [List.getElem_append_left inside, List.getElem_append_left within, List.getElem_take, snapshot_item]
      have skip : ¬ (used ≤ i ∧ i < used + n) := by omega
      rw [if_neg skip]
    · by_cases inner : i < used+n
      · have inside : i < ((snapshot before p capacity).take used ++ snapshot before src n).length := by
          rw [prefLen]; exact inner
        have past : ((snapshot before p capacity).take used).length ≤ i := by rw [lengths]; omega
        rw [List.getElem_append_left inside, List.getElem_append_right past, snapshot_item]
        simp only [lengths]
        rw [if_pos (by omega)]
      · have past : ((snapshot before p capacity).take used ++ snapshot before src n).length ≤ i := by
          rw [prefLen]; omega
        rw [List.getElem_append_right past, List.getElem_drop, snapshot_item]
        simp only [prefLen, if_neg (show ¬ (used ≤ i ∧ i < used + n) by omega)]
        congr 3
        omega

theorem output_of_bytes {p} {m : Model p} (k : Public) (s t : m.State)
    (geometry : Geometry p k) (room : fits k.used k.count)
    (count : m.word t k.state = BitVec.ofNat 64 (k.used + k.count))
    (copy : ∀ i < k.count, m.byte t (atOffset (dst k) i) = m.byte s (atOffset k.src i))
    (frame : Frame m k s t) : OutputAgrees m k s t := by
  unfold OutputAgrees result reference
  rw [if_pos room]
  refine ⟨count, snapshot_append _ _ _ _ _ _ room ?_⟩
  intro i hi
  by_cases hin : k.used ≤ i ∧ i < k.used + k.count
  · have hspan : i - k.used < k.count := by omega
    rw [if_pos hin, ← copy (i - k.used) hspan, offset_add, at_dst]
    have arith : 8 + k.used + (i - k.used) = 8 + i := by omega
    rw [arith]
  · rw [if_neg hin]
    exact frame.2 _ (offsetOutsideCount geometry.validState i hi)
      (noOtherDestination geometry.validState room hi hin)

attribute [local irreducible] snapshot

theorem output_of_rejection {p} {m : Model p} (k : Public) (s t : m.State)
    (room : ¬ fits k.used k.count)
    (count : m.word t k.state = BitVec.ofNat 64 k.used)
    (bytes : ∀ a, m.byte t a = m.byte s a) : OutputAgrees m k s t := by
  unfold OutputAgrees result reference
  rw [if_neg room]
  constructor
  · exact count
  · have agree : m.byte t = m.byte s := funext bytes
    change snapshot (m.byte t) (atOffset k.state 8) capacity = snapshot (m.byte s) (atOffset k.state 8) capacity
    exact congrArg (fun read : Address → Byte => snapshot read (atOffset k.state 8) capacity) agree

structure Facts {p} (m : Model p) (l : Quic.Put24.Contract.Load p) (s : m.State)
    (es : List Access) (t : m.State) : Prop where
  disclosure : Disclosure m (m.key l s) s t
  rollback : Rollback m s t
  copied : fits (m.key l s).used (m.key l s).count →
    ∀ i < (m.key l s).count, m.byte t (atOffset (dst (m.key l s)) i) = m.byte s (atOffset (m.key l s).src i)
  abi : m.abi l s t
  borrowed : Borrowed p (m.key l s) (m.outside s)
  safe : ∀ e ∈ es, Safe p (m.key l s) e
  size : es.length ≤ workBound p (m.key l s).count
  ordinary : ∀ e ∈ es, m.ordinary l.actualEntry e

theorem completed {p} (m : Model p)
    (loading : Quic.Put24.Contract.LoadPreserved p)
    (existsRun : ∀ l s, m.entry l s → ∃ es t, m.run l s es t)
    (allRuns : Across m (Facts m))
    (paired : Pair m Eq) : Baseline.Equal (requirements m) := by
  have status := fun l s es t hs hr => (allRuns l s es t hs hr).disclosure.1
  have sufficient : (requirements m).sufficientCapacity := by
    intro l s es t hs hr
    change fits (m.key l s).used (m.key l s).count → m.status t = 0
    intro room
    have h := status l s es t hs hr
    unfold StatusAgrees result reference at h
    rw [if_pos room] at h
    exact h
  have output := fun l s es t hs hr => (allRuns l s es t hs hr).disclosure.2.1
  have copied := fun l s es t hs hr => (allRuns l s es t hs hr).copied
  have rollback := fun l s es t hs hr => (allRuns l s es t hs hr).rollback
  have commits : (requirements m).commitPropagation := fun l s es t hs hr =>
    ⟨(allRuns l s es t hs hr).disclosure, rollback l s es t hs hr⟩
  have footprint : (requirements m).memoryBounds := fun l s es t hs hr =>
    ⟨(allRuns l s es t hs hr).borrowed, (allRuns l s es t hs hr).disclosure.2.2,
      (allRuns l s es t hs hr).safe⟩
  have abi := fun l s es t hs hr => (allRuns l s es t hs hr).abi
  have bounded := fun l s es t hs hr => (allRuns l s es t hs hr).size
  have disclosed := fun l s es t hs hr => (allRuns l s es t hs hr).disclosure
  have timing : ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum := by
    intro charge l l' s s' es es' t t' hs hs' hr hr' hk
    rw [paired l l' s s' es es' t t' hs hs' hr hr' hk]
  have interactions := fun l s es t hs hr => (allRuns l s es t hs hr).ordinary
  exact ⟨status, sufficient, ⟨storedAgrees, output⟩, copied, rollback, commits, footprint,
    ⟨footprint, interactions⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, interactions, interactions,
    interactions, interactions, interactions, ⟨loading, abi⟩, ⟨footprint, interactions⟩, interactions,
    ⟨existsRun, bounded⟩, ⟨⟨existsRun, bounded⟩, interactions⟩, disclosed, paired, paired,
    timing, disclosed, timing, interactions, ⟨rollback, interactions⟩, interactions, interactions⟩

end Quic.AppendIn.Leaf
