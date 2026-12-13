import Expected.QuicAlpnLibp2pRISCV64Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.AlpnLibp2p.RISCV64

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

def Safe (p : Public) (e : Access) : Prop :=
  0 < e.fetch ∧ Inside (region p.entry (imageExtent .linuxRV)) e.pc e.fetch ∧
    AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry

private theorem safeEvent (p : Public) (g : EntryGeometry .linuxRV p) (i : Nat)
    (fit : i < 48) (r w : Option (Address × Nat))
    (hr : AllowsRead .linuxRV p r) (hw : AllowsWrite p w) : Safe p (event p i r w) := by
  have facts : ∀ j : Fin 48, 0 < widths[j.val]! ∧ widths[j.val]! ≤ 4 ∧ offsets[j.val]! < 150 ∧
      offsets[j.val]! + max widths[j.val]! 4 ≤ 152 := by decide +kernel
  have ⟨wp, wl, count, endFit⟩ := facts ⟨i, fit⟩
  change offsets[i]! + max widths[i]! 4 ≤ 152 at endFit
  have widthPos : 0 < actualWidth (site p.entry i) widths[i]! := by
    unfold actualWidth
    split
    · decide
    · exact wp
  have widthFit : offsets[i]! + actualWidth (site p.entry i) widths[i]! ≤ 152 := by
    unfold actualWidth
    split <;> omega
  exact ⟨widthPos, inside p.entry 152 offsets[i]! _ g.codeValid widthPos widthFit, hr, hw,
    List.mem_map.mpr ⟨_, by rw [getElem!_pos offsets i fit]; exact List.getElem_mem fit, rfl⟩⟩

private theorem safeBare (p : Public) (g : EntryGeometry .linuxRV p) {i : Nat}
    (h : i < 48) : Safe p (event p i) := safeEvent p g i h none none trivial trivial

private theorem safeRead (p : Public) (g : EntryGeometry .linuxRV p) {i off : Nat}
    (h : i < 48) (fit : off < p.extent) : Safe p (readAt p i off) :=
  safeEvent p g i h _ none (Or.inr (Or.inl (inside _ _ _ _ g.spanValid (by decide) (by omega)))) trivial

private theorem safeStore (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (he : e ∈ store p) : Safe p e := by
  simp only [store, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact safeEvent p g 45 (by decide) none _ trivial (by simp [AllowsWrite, Inside, region])
  · exact safeBare p g (by decide)
  · exact safeBare p g (by decide)

private theorem safeReject (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (h : e ∈ reject p) : Safe p e := by
  rcases List.mem_cons.mp h with rfl | h
  · exact safeBare p g (by decide)
  · exact safeStore p g e h

private theorem safeSites (p : Public) (g : EntryGeometry .linuxRV p)
    (indices : List Nat) (hi : ∀ i ∈ indices, i < 48) (e : Access) (h : e ∈ sites p indices) :
    Safe p e := by
  obtain ⟨i, hm, rfl⟩ := List.mem_map.mp h
  exact safeBare p g (hi i hm)

private theorem safeName (p : Public) (g : EntryGeometry .linuxRV p)
    (bytes name : List UInt8) (off i : Nat)
    (fit : off + i + bytes.length ≤ p.extent) (len : i + name.length ≤ 6) :
    ∀ e ∈ compareName p off i bytes name, Safe p e := by
  intro e h
  match bytes, name with
  | [], [] =>
    have eq : e = event p 39 := List.mem_singleton.mp h
    subst e
    exact safeBare p g (by decide)
  | [], _ :: _ => simp [compareName] at h
  | _ :: _, [] => simp [compareName] at h
  | a :: tail, b :: expected =>
    simp only [compareName, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · exact safeRead p g (by simp at len; omega) (by simp at fit; omega)
    · apply safeSites p g _ _ e h
      intro j hj
      simp at hj len
      omega
    · split at h
      · exact safeName p g tail expected off (i+1) (by simp at fit; omega) (by simp at len; omega) e h
      · cases h
termination_by name.length

theorem safeScan (p : Public) (g : EntryGeometry .linuxRV p)
    (fuel : Nat) (bytes : List UInt8) (off : Nat) (fit : off + bytes.length ≤ p.extent) :
    ∀ e ∈ scanTrace p fuel off bytes, Safe p e := by
  induction fuel generalizing bytes off with
  | zero =>
    intro e he
    cases bytes <;> exact safeReject p g e he
  | succ fuel ih =>
    intro e he
    cases bytes with
    | nil => exact safeReject p g e he
    | cons size rest =>
      simp only [scanTrace, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact safeRead p g (by decide) (by simp at fit; omega)
      · exact safeBare p g (by decide)
      split at he
      · exact safeReject p g e he
      · rcases List.mem_append.mp he with a | he
        · exact safeSites p g _ (by decide) e a
        split at he
        · exact safeReject p g e he
        · rename_i valid
          rcases List.mem_append.mp he with a | he
          · rcases List.mem_append.mp a with a | a
            · rcases List.mem_append.mp a with a | a
              · exact safeSites p g [19,20] (by decide) e a
              · split at a
                · apply safeName p g (rest.take 6) protocol (off+1) 0 _ (by decide) e a
                  simp at fit ⊢
                  omega
                · cases a
            · exact safeSites p g [40,41,42] (by decide) e a
          split at he
          · rcases List.mem_cons.mp he with rfl | h
            · exact safeBare p g (by decide)
            · exact safeStore p g e h
          · exact ih _ _ (by simp at fit ⊢; omega) e he

theorem safeTrace (p : Public) (g : EntryGeometry .linuxRV p)
    (size : p.bytes.length = p.extent) (e : Access) (he : e ∈ trace p) : Safe p e := by
  unfold trace at he
  rcases List.mem_cons.mp he with rfl | he
  · exact safeEvent p g 0 (by decide) _ none (Or.inl (by simp [Inside, region])) trivial
  rcases List.mem_append.mp he with sites123 | he
  · exact safeSites p g _ (by decide) e sites123
  split at he
  · exact safeReject p g e he
  · rename_i lower
    rcases List.mem_append.mp he with sites456 | he
    · exact safeSites p g _ (by decide) e sites456
    split at he
    · exact safeReject p g e he
    · rcases List.mem_cons.mp he with rfl | he
      · exact safeRead p g (by decide) (by omega)
      rcases List.mem_cons.mp he with rfl | he
      · exact safeRead p g (by decide) (by omega)
      rcases List.mem_append.mp he with middle | he
      · exact safeSites p g _ (by decide) e middle
      split at he
      · rename_i hi lo rest splitBytes
        split at he
        · rcases List.mem_cons.mp he with rfl | h
          · exact safeBare p g (by decide)
          · have fits : 2 + rest.length ≤ p.extent := by rw [← size, splitBytes]; simp; omega
            exact safeScan p g rest.length rest 2 fits e h
        · exact safeReject p g e he
      · exact safeReject p g e he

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

end Quic.AlpnLibp2p.RISCV64
