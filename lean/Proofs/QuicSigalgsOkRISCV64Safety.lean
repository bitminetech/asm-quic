import Proofs.QuicSigalgsOkRISCV64Walk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.SigalgsOk.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)

theorem addressNat (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (address base i).toNat = base.toNat + i := by
  change base.toNat + size ≤ 2^64 at valid
  have hi : i < 2^64 := by omega
  have hsum : base.toNat + i < 2^64 := by omega
  simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hsum]

theorem addressInside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (region base size).Contains (address base i) := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat < base.toNat + size
  rw [addressNat base size i valid h]
  omega

private theorem inside (base : Address) (size i width : Nat)
    (valid : (region base size).Valid) (positive : 0 < width) (fit : i + width ≤ size) :
    Inside (region base size) (address base i) width := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat + width ≤ base.toNat + size
  rw [addressNat base size i valid (by omega)]
  omega

def Safe (p : Public) (e : Access) : Prop :=
  0 < e.fetch ∧ Inside (region p.entry (imageExtent .linuxRV)) e.pc e.fetch ∧
    AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ sites.map (address p.entry)

private theorem safeEvent (p : Public) (g : EntryGeometry .linuxRV p) (i : Nat)
    (fit : i ∈ sites) (r w : Option (Address × Nat))
    (hr : AllowsRead .linuxRV p r) (hw : AllowsWrite p w) : Safe p (event p i r w) := by
  have width : 0 < fetchWidth i ∧ i + fetchWidth i ≤ 82 := by
    rcases allSites fit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨width.1, inside _ _ _ _ g.codeValid width.1 width.2, hr, hw,
    List.mem_map.mpr ⟨i, fit, rfl⟩⟩

private theorem safeBare (p : Public) (g : EntryGeometry .linuxRV p) {i : Nat}
    (h : i ∈ sites) : Safe p (event p i) := safeEvent p g i h none none trivial trivial

private theorem safeRead (p : Public) (g : EntryGeometry .linuxRV p) {i off : Nat}
    (h : i ∈ sites) (fit : off < p.extent) : Safe p (readAt p i off) :=
  safeEvent p g i h _ none (Or.inr (Or.inl (inside _ _ _ _ g.spanValid (by decide) (by omega)))) trivial

private theorem safeStore (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (he : e ∈ store p) : Safe p e := by
  simp only [store, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact safeEvent p g 72 (by decide) none _ trivial (by simp [AllowsWrite, Inside, region])
  · exact safeBare p g (by decide)
  · exact safeBare p g (by decide)

theorem safeScan (p : Public) (g : EntryGeometry .linuxRV p)
    (bytes : List UInt8) (off : Nat) (fit : off + bytes.length ≤ p.extent) :
    ∀ e ∈ scanTrace p off bytes, Safe p e := by
  intro e present
  match bytes with
  | [] => exact safeStore p g e present
  | [_] => exact safeStore p g e present
  | hi :: lo :: rest =>
    simp only [scanTrace, List.mem_cons, List.mem_append] at present
    rcases present with (((rfl | rfl | rfl | pair) | middle) | suffix)
    · exact safeBare p g (by decide)
    · exact safeRead p g (by decide) (by simp at fit; omega)
    · exact safeRead p g (by decide) (by simp at fit; omega)
    · simp [events] at pair
      rcases pair with rfl | rfl <;> exact safeBare p g (by decide)
    · split at middle
      · simp [events] at middle
        rcases middle with rfl | rfl <;> exact safeBare p g (by decide)
      · cases middle
    · split at suffix
      · rcases List.mem_cons.mp suffix with rfl | h
        · exact safeBare p g (by decide)
        · exact safeStore p g e h
      · rcases List.mem_append.mp suffix with pair | h
        · simp [events] at pair
          rcases pair with rfl | rfl <;> exact safeBare p g (by decide)
        · split at h
          · rcases List.mem_cons.mp h with rfl | tail
            · exact safeBare p g (by decide)
            · exact safeStore p g e tail
          · exact safeScan p g rest (off+2) (by simp at fit; omega) e h
termination_by bytes.length

theorem safeTrace (p : Public) (g : EntryGeometry .linuxRV p)
    (size : p.bytes.length = p.extent) (e : Access) (he : e ∈ trace p) : Safe p e := by
  rw [traceSplit, List.mem_append] at he
  rcases he with head | tail
  · by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent
    all_goals simp [entryTrace, hs, hl, events] at head
    all_goals
      rcases head with rfl | rfl | rfl | rfl | tail
      · exact safeEvent p g 0 (by decide) _ none
          (Or.inl (by simp [Inside, region])) trivial
      · exact safeBare p g (by decide)
      · exact safeBare p g (by decide)
      · exact safeBare p g (by decide)
      all_goals try solve | rcases tail with rfl | rfl | rfl | rfl | rfl <;> exact safeBare p g (by decide)
      all_goals rcases tail with rfl | rfl | rfl <;> exact safeBare p g (by decide)
  · split at tail
    · rename_i good
      obtain ⟨lower, _, _⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0 := by
        simpa only [guards, decide_eq_true_eq] using good
      rcases List.mem_append.mp tail with mid | fin
      · simp [validationTrace] at mid
        rcases mid with rfl | rfl | rfl | rfl | rfl | rfl
        · exact safeRead p g (by decide) (by omega)
        · exact safeRead p g (by decide) (by omega)
        all_goals exact safeBare p g (by decide)
      · split at fin
        · rename_i hi lo rest splitBytes
          split at fin
          · have fits : 2 + rest.length ≤ p.extent := by rw [← size, splitBytes]; simp; omega
            exact safeScan p g rest 2 fits e fin
          · exact safeStore p g e fin
        · exact safeStore p g e fin
    · exact safeStore p g e tail

theorem scanBound (p : Public) (off : Nat) (bytes : List UInt8) :
    (scanTrace p off bytes).length ≤ 4 + 9 * (bytes.length / 2) := by
  match bytes with
  | [] => simp [scanTrace, store]
  | [_] => simp [scanTrace, store]
  | hi :: lo :: rest =>
    have ih := scanBound p (off+2) rest
    by_cases ha : hi == 4 <;> by_cases hb : lo == 3 <;> by_cases h : rest.isEmpty = true <;>
      simp [scanTrace, events, ha, hb, h, store] <;> omega
termination_by bytes.length

theorem traceBound (p : Public) (hsize : p.bytes.length = p.extent) :
    (trace p).length ≤ 28 + 9 * (p.extent / 2) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;> by_cases hp : p.extent % 2 = 0
  all_goals
    simp [trace, events, store, hs, hl, hp]
    try omega
  split
  · rename_i a b rest eq
    have bnd := scanBound p 2 rest
    rw [eq] at hsize
    simp at hsize
    split <;> simp [store] <;> omega
  · simp [store]; omega

end Quic.SigalgsOk.RISCV64
