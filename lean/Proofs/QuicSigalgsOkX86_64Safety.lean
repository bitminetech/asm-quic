import Proofs.QuicSigalgsOkX86_64Result

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.SigalgsOk.X86_64

open X86
open Quic.Baseline (Address Region)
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

def Safe (os : OS) (p : Public) (e : Access) : Prop :=
  0 < e.fetch ∧ Inside (region p.entry (imageExtent os.profile)) e.pc e.fetch ∧
    AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry

private theorem safeEvent (os : OS) (p : Public) (g : EntryGeometry os.profile p) (i : Nat)
    (fit : i < 29) (r w : Option (Address × Nat))
    (hr : AllowsRead os.profile p r) (hw : AllowsWrite p w) : Safe os p (event p i r w) := by
  have hsize : imageExtent os.profile = 90 := by cases os <;> rfl
  have gv := g.codeValid
  rw [hsize] at gv
  have bounds : ∀ j : Fin 29, 0 < width offsets[j.val]! ∧
      offsets[j.val]! + width offsets[j.val]! ≤ 90 := by decide +kernel
  have known : ∀ j : Fin 29, offsets[j.val]! ∈ offsets := by decide +kernel
  have h := bounds ⟨i, fit⟩
  refine ⟨h.1, ?_, hr, hw, ?_⟩
  · rw [hsize]
    exact inside _ _ _ _ gv h.1 h.2
  · exact List.mem_map.mpr ⟨_, known ⟨i, fit⟩, rfl⟩

private theorem safeBare (os : OS) (p : Public) (g : EntryGeometry os.profile p) {i : Nat}
    (h : i < 29) : Safe os p (event p i) := safeEvent os p g i h none none trivial trivial

private theorem safeRead (os : OS) (p : Public) (g : EntryGeometry os.profile p) {i off : Nat}
    (h : i < 29) (fit : off < p.extent) : Safe os p (readAt p i off) :=
  safeEvent os p g i h _ none (Or.inr (Or.inl (inside _ _ _ _ g.spanValid (by decide) (by omega)))) trivial

private theorem safeStore (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ store p) : Safe os p e := by
  simp only [store, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact safeEvent os p g 26 (by decide) none _ trivial (by simp [AllowsWrite, Inside, region])
  · exact safeBare os p g (by decide)
  · have size : os.profile.stack = 8 := by cases os <;> rfl
    exact safeEvent os p g 28 (by decide) _ none
      (Or.inr (Or.inr (by simp [Inside, region, size]))) trivial

theorem safeScan (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (bytes : List UInt8) (off : Nat) (fit : off + bytes.length ≤ p.extent) :
    ∀ e ∈ scanTrace p off bytes, Safe os p e := by
  intro e present
  match bytes with
  | [] => exact safeStore os p g e present
  | [_] => exact safeStore os p g e present
  | hi :: lo :: rest =>
    simp only [scanTrace, List.mem_cons, List.mem_append] at present
    rcases present with (((rfl | rfl | rfl | pair) | middle) | suffix)
    · exact safeBare os p g (by decide)
    · exact safeRead os p g (by decide) (by simp at fit; omega)
    · exact safeRead os p g (by decide) (by simp at fit; omega)
    · simp [sites] at pair
      rcases pair with rfl | rfl <;> exact safeBare os p g (by decide)
    · split at middle
      · simp [sites] at middle
        rcases middle with rfl | rfl <;> exact safeBare os p g (by decide)
      · cases middle
    · split at suffix
      · rcases List.mem_cons.mp suffix with rfl | h
        · exact safeBare os p g (by decide)
        · exact safeStore os p g e h
      · rcases List.mem_append.mp suffix with pair | h
        · simp [sites] at pair
          rcases pair with rfl | rfl <;> exact safeBare os p g (by decide)
        · split at h
          · rcases List.mem_cons.mp h with rfl | tail
            · exact safeBare os p g (by decide)
            · exact safeStore os p g e tail
          · exact safeScan os p g rest (off+2) (by simp at fit; omega) e h
termination_by bytes.length

theorem safeTrace (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (size : p.bytes.length = p.extent) (e : Access) (he : e ∈ trace p) : Safe os p e := by
  rw [traceSplit, List.mem_append] at he
  rcases he with head | tail
  · by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent
    all_goals simp [entryRows, hs, hl, counted, bare] at head
    all_goals
      rcases head with rfl | rfl | rfl | rfl | tail
      · exact safeEvent os p g 0 (by decide) _ none
          (Or.inl (by simp [Inside, region])) trivial
      · exact safeBare os p g (by decide)
      · exact safeBare os p g (by decide)
      · exact safeBare os p g (by decide)
      all_goals try solve | rcases tail with rfl | rfl | rfl | rfl <;> exact safeBare os p g (by decide)
      all_goals rcases tail with rfl | rfl <;> exact safeBare os p g (by decide)
  · split at tail
    · rename_i good
      obtain ⟨lower, _, _⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0 := by
        simpa only [guards, decide_eq_true_eq] using good
      rcases List.mem_append.mp tail with mid | fin
      · simp [validationRows, bare, readRow] at mid
        rcases mid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safeRead os p g (by decide) (by omega)
        · exact safeRead os p g (by decide) (by omega)
        all_goals exact safeBare os p g (by decide)
      · split at fin
        · rename_i hi lo rest splitBytes
          split at fin
          · have fits : 2 + rest.length ≤ p.extent := by rw [← size, splitBytes]; simp; omega
            exact safeScan os p g rest 2 fits e fin
          · exact safeStore os p g e fin
        · exact safeStore os p g e fin
    · exact safeStore os p g e tail

theorem scanBound (p : Public) (off : Nat) (bytes : List UInt8) :
    (scanTrace p off bytes).length ≤ 4 + 9 * (bytes.length / 2) := by
  match bytes with
  | [] => simp [scanTrace, store]
  | [_] => simp [scanTrace, store]
  | hi :: lo :: rest =>
    have ih := scanBound p (off+2) rest
    by_cases ha : hi == 4 <;> by_cases hb : lo == 3 <;> by_cases h : rest.isEmpty = true <;>
      simp [scanTrace, sites, ha, hb, h, store] <;> omega
termination_by bytes.length

theorem traceBound (p : Public) (hsize : p.bytes.length = p.extent) :
    (trace p).length ≤ 28 + 9 * (p.extent / 2) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;> by_cases hp : p.extent % 2 = 0
  all_goals
    simp [trace, sites, store, hs, hl, hp]
    try omega
  split
  · rename_i a b rest eq
    have bnd := scanBound p 2 rest
    rw [eq] at hsize
    simp at hsize
    split <;> simp [store] <;> omega
  · simp [store]; omega

end Quic.SigalgsOk.X86_64
