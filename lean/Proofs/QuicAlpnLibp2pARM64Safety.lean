import Proofs.QuicAlpnLibp2pARM64Result

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.AlpnLibp2p.ARM64

open Arm64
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
    (fit : i < 50) (r w : Option (Address × Nat))
    (hr : AllowsRead os.profile p r) (hw : AllowsWrite p w) : Safe os p (event p i r w) := by
  have hsize : imageExtent os.profile = 200 := by cases os <;> rfl
  have gv := g.codeValid
  rw [hsize] at gv
  refine ⟨by change 0 < 4; decide, ?_, hr, hw, ?_⟩
  · unfold event site
    rw [hsize]
    change Inside (region p.entry 200) (address p.entry (4*i)) 4
    exact inside _ _ _ _ gv (by decide) (by omega)
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr fit, rfl⟩

private theorem safeBare (os : OS) (p : Public) (g : EntryGeometry os.profile p) {i : Nat}
    (h : i < 50) : Safe os p (event p i) := safeEvent os p g i h none none trivial trivial

private theorem safeRead (os : OS) (p : Public) (g : EntryGeometry os.profile p) {i off : Nat}
    (h : i < 50) (fit : off < p.extent) : Safe os p (readAt p i off) :=
  safeEvent os p g i h _ none (Or.inr (Or.inl (inside _ _ _ _ g.spanValid (by decide) (by omega)))) trivial

private theorem safeStore (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ store p) : Safe os p e := by
  simp only [store, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact safeEvent os p g 47 (by decide) none _ trivial (by simp [AllowsWrite, Inside, region])
  · exact safeBare os p g (by decide)
  · exact safeBare os p g (by decide)

private theorem safeReject (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (h : e ∈ reject p) : Safe os p e := by
  rcases List.mem_cons.mp h with rfl | h
  · exact safeBare os p g (by decide)
  · exact safeStore os p g e h

private theorem safeSites (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (indices : List Nat) (hi : ∀ i ∈ indices, i < 50) (e : Access) (h : e ∈ sites p indices) :
    Safe os p e := by
  obtain ⟨i, hm, rfl⟩ := List.mem_map.mp h
  exact safeBare os p g (hi i hm)

private theorem safeName (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (bytes name : List UInt8) (off i : Nat)
    (fit : off + i + bytes.length ≤ p.extent) (len : i + name.length ≤ 6) :
    ∀ e ∈ compareName p off i bytes name, Safe os p e := by
  intro e h
  match bytes, name with
  | [], [] =>
    have eq : e = event p 41 := List.mem_singleton.mp h
    subst e
    exact safeBare os p g (by decide)
  | [], _ :: _ => simp [compareName] at h
  | _ :: _, [] => simp [compareName] at h
  | a :: tail, b :: expected =>
    simp only [compareName, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · exact safeRead os p g (by simp at len; omega) (by simp at fit; omega)
    · apply safeSites os p g _ _ e h
      intro j hj
      simp at hj len
      omega
    · split at h
      · exact safeName os p g tail expected off (i+1) (by simp at fit; omega) (by simp at len; omega) e h
      · cases h
termination_by name.length

theorem safeScan (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (fuel : Nat) (bytes : List UInt8) (off : Nat) (fit : off + bytes.length ≤ p.extent) :
    ∀ e ∈ scanTrace p fuel off bytes, Safe os p e := by
  induction fuel generalizing bytes off with
  | zero =>
    intro e he
    cases bytes <;> exact safeReject os p g e he
  | succ fuel ih =>
    intro e he
    cases bytes with
    | nil => exact safeReject os p g e he
    | cons size rest =>
      simp only [scanTrace, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact safeRead os p g (by decide) (by simp at fit; omega)
      · exact safeBare os p g (by decide)
      split at he
      · exact safeReject os p g e he
      · rcases List.mem_append.mp he with a | he
        · exact safeSites os p g _ (by decide) e a
        split at he
        · exact safeReject os p g e he
        · rename_i valid
          rcases List.mem_append.mp he with a | he
          · rcases List.mem_append.mp a with a | a
            · rcases List.mem_append.mp a with a | a
              · exact safeSites os p g [21,22] (by decide) e a
              · split at a
                · apply safeName os p g (rest.take 6) protocol (off+1) 0 _ (by decide) e a
                  simp at fit ⊢
                  omega
                · cases a
            · exact safeSites os p g [42,43,44] (by decide) e a
          split at he
          · rcases List.mem_cons.mp he with rfl | h
            · exact safeBare os p g (by decide)
            · exact safeStore os p g e h
          · exact ih _ _ (by simp at fit ⊢; omega) e he

theorem safeTrace (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (size : p.bytes.length = p.extent) (e : Access) (he : e ∈ trace p) : Safe os p e := by
  rw [traceSplit, List.mem_append] at he
  rcases he with head | tail
  · by_cases hs : p.extent < 4
    · simp [entryRows, hs, counted, bare] at head
      rcases head with rfl | rfl | rfl | rfl
      · exact safeEvent os p g 0 (by decide) _ none (Or.inl (by simp [Inside, region])) trivial
      all_goals exact safeBare os p g (by decide)
    · simp [entryRows, hs, counted, bare] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact safeEvent os p g 0 (by decide) _ none (Or.inl (by simp [Inside, region])) trivial
      all_goals exact safeBare os p g (by decide)
  · split at tail
    · rename_i good
      obtain ⟨lower, _⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by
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
          · rcases List.mem_cons.mp fin with rfl | h
            · exact safeBare os p g (by decide)
            · have fits : 2 + rest.length ≤ p.extent := by rw [← size, splitBytes]; simp; omega
              exact safeScan os p g rest.length rest 2 fits e h
          · exact safeReject os p g e fin
        · exact safeReject os p g e fin
    · exact safeReject os p g e tail

private theorem nameBound (p : Public) (off i : Nat) (bytes name : List UInt8) :
    (compareName p off i bytes name).length ≤ 1 + 3*name.length := by
  induction name generalizing bytes i with
  | nil => cases bytes <;> simp [compareName]
  | cons c name ih =>
    cases bytes with
    | nil => simp [compareName]
    | cons b bytes =>
      by_cases hb : b = c <;> simp [compareName, sites, hb]
      all_goals have h := ih (i+1) bytes
      all_goals omega

theorem scanBound (p : Public) (off fuel : Nat) (bytes : List UInt8) :
    (scanTrace p fuel off bytes).length ≤ 10 + 30 * (bytes.length / 2) := by
  induction fuel generalizing bytes off with
  | zero => cases bytes <;> simp [scanTrace, reject, store] <;> omega
  | succ fuel ih =>
    cases bytes with
    | nil => simp [scanTrace, reject, store]
    | cons size rest =>
      by_cases z : size = 0
      · simp [scanTrace, z, reject, store]; omega
      by_cases over : rest.length < size.toNat
      · simp [scanTrace, z, over, sites, reject, store] <;> omega
      have pos : 1 ≤ size.toNat := by
        have h : size.toNat ≠ 0 := by simpa [← UInt8.toNat_inj] using z
        omega
      have fits : size.toNat ≤ rest.length := by omega
      have hl : ((if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []).length) ≤ 19 := by
        split
        · exact nameBound _ _ _ _ _
        · simp
      have down := ih (off+1+size.toNat) (rest.drop size.toNat)
      simp [List.length_drop] at down
      by_cases last : size.toNat = rest.length
      · simp only [scanTrace, beq_iff_eq, z, if_false, over, last, if_pos, List.length_cons, List.length_append]
        simp [sites, store] at hl ⊢
        omega
      · simp only [scanTrace, beq_iff_eq, z, if_false, over, last, List.length_cons, List.length_append]
        simp [sites, beq_iff_eq] at hl ⊢
        omega

theorem traceBound (p : Public) (hsize : p.bytes.length = p.extent) :
    (trace p).length ≤ 25 + 30 * (p.extent / 2) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent
  all_goals
    simp [trace, sites, reject, store, hs, hl]
    try omega
  cases h : p.bytes with
  | nil => simp <;> omega
  | cons hi tail =>
    cases tail with
    | nil => simp <;> omega
    | cons lo rest =>
      by_cases eq : uint16 hi lo = rest.length
      · have hbound := scanBound p 2 rest.length rest
        simp [eq]
        simp [h] at hsize
        omega
      · simp [eq, reject, store]; omega

end Quic.AlpnLibp2p.ARM64
