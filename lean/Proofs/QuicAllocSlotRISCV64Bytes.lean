import Proofs.QuicAllocSlotRISCV64Run

namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)

theorem bytes_mem_congr {a : Invocation} {s t : RAMMachine} (h : s.mem = t.mem) :
    bytes a s = bytes a t := by
  funext q
  simp only [bytes, read, h]

private theorem patch_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
    (small : w ≤ 8) (i : Nat) (hi : i < w) :
    (patch s v w data).mem[(v + BitVec.ofNat 64 i).toNat]? =
      some ((data >>> (8 * i)).setWidth 8) := by
  let step := fun m j => patchRAM m (v + BitVec.ofNat 64 j) ((data >>> (8 * j)).setWidth 8)
  let q := (v + BitVec.ofNat 64 i).toNat
  have apart (j : Nat) (hj : j < w) (neq : i ≠ j) : q ≠ (v + BitVec.ofNat 64 j).toNat := by
    intro eq
    unfold q at eq
    have jl : j < 2^64 := by omega
    have il : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at eq
    have bound := v.isLt
    omega
  have keep (xs : List Nat) (m : RAMMachine) (h : ∀ j ∈ xs, j < w ∧ i ≠ j) :
      (xs.foldl step m).mem[q]? = m.mem[q]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))]
      obtain ⟨lim, ne⟩ := h j (by simp)
      exact patchRAM_outside _ _ _ _ (apart j lim ne)
  have loop (xs : List Nat) (m : RAMMachine) (nd : xs.Nodup)
      (h : ∀ j ∈ xs, j < w) (hit : i ∈ xs) :
      (xs.foldl step m).mem[q]? = some ((data >>> (8 * i)).setWidth 8) := by
    induction xs generalizing m with
    | nil => simp at hit
    | cons j xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hit with rfl | tail
      · rw [keep _ _ (fun k hk => ⟨h k (List.mem_cons_of_mem i hk), fun eq =>
            (List.nodup_cons.mp nd).1 (eq ▸ hk)⟩)]
        exact patchRAM_at _ _ _
      · exact ih _ (List.nodup_cons.mp nd).2 (fun k hk => h k (List.mem_cons_of_mem j hk)) tail
  exact loop _ _ List.nodup_range (fun j hj => List.mem_range.mp hj) (List.mem_range.mpr hi)

theorem patch_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (s : RAMMachine) (base w : Nat) (small : w ≤ 8)
    (data : BitVec (8 * w)) (fit : base + w ≤ 2^64)
    (access : siteWrite (key load.actualEntry a) (BitVec.ofNat 64 base) w) (q : Nat) :
    bytes a (patch s (a.physical (BitVec.ofNat 64 base)) w data) q =
      if base ≤ q ∧ q < base + w then UInt8.ofBitVec ((data >>> (8 * (q - base))).setWidth 8)
      else bytes a s q := by
  by_cases inside : base ≤ q ∧ q < base + w
  · rw [if_pos inside]
    have bound : q < 2^64 := by omega
    have idx : q - base < w := by omega
    have eq : BitVec.ofNat 64 base + BitVec.ofNat 64 (q - base) = BitVec.ofNat 64 q := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le inside.1]
    unfold bytes read
    rw [if_pos bound, ← eq, e.writeLinear _ _ access _ idx, patch_byte _ _ _ _ small _ idx]
    rfl
  · rw [if_neg inside]
    unfold bytes read
    by_cases bound : q < 2^64
    · rw [if_pos bound, if_pos bound, patch_outside]
      intro i hi eq
      rw [← e.writeLinear _ _ access _ hi] at eq
      have hit := e.physicalInjective _ _ _ access _ hi (BitVec.eq_of_toNat_eq eq.symm)
      rw [← BitVec.ofNat_add] at hit
      have nat := congrArg BitVec.toNat hit
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + i < 2^64),
        Nat.mod_eq_of_lt bound] at nat
      omega
    · rw [if_neg bound, if_neg bound]

theorem toLE_shift (w bits : Nat) (v : BitVec bits) (j : Nat) (h : j < w) :
    (EthLib.Base.ByteOrder.toLE w v.toNat).getD j 0 =
      UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

private theorem zero_slot_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (s : RAMMachine) (slot n q : Nat) (fit : slot + 8 * (n + 1) ≤ 2^64)
    (scope : ∀ j, 1 ≤ j → j ≤ n →
      siteWrite (key load.actualEntry a) (BitVec.ofNat 64 (slot + 8 * j)) 8) :
    bytes a (zeroWords a (BitVec.ofNat 64 slot) n s) q =
      if slot + 8 ≤ q ∧ q < slot + 8 * (n + 1) then 0 else bytes a s q := by
  induction n generalizing s with
  | zero => simp [zeroWords, show ¬ (slot + 8 ≤ q ∧ q < slot + 8) by omega]
  | succ n ih =>
    have ok : slot + 8 * (n + 1) + 8 ≤ 2^64 := by omega
    unfold zeroWords
    rw [← BitVec.ofNat_add, ih _ (by omega) (fun j lo hi => scope j lo (by omega)),
      patch_bytes e _ _ 8 (by decide) _ ok (scope (n + 1) (by omega) (by omega))]
    by_cases inside : slot + 8 ≤ q ∧ q < slot + 8 * (n + 1)
    · simp [inside, show slot + 8 ≤ q ∧ q < slot + 8 * (n + 1 + 1) by omega]
    · rw [if_neg inside]
      by_cases last : slot + 8 * (n + 1) ≤ q ∧ q < slot + 8 * (n + 1) + 8
      · simp [last, show slot + 8 ≤ q ∧ q < slot + 8 * (n + 1 + 1) by omega]
      · simp [last, show ¬ (slot + 8 ≤ q ∧ q < slot + 8 * (n + 1 + 1)) by omega]


private theorem genNat (a : Invocation) (s : RAMMachine) (v : Address) (fit : v.toNat + 4 ≤ 2^64) :
    ((increment (genValue a s v)).setWidth 32).toNat =
      (readLE (bytes a s) v.toNat 4 + 1) % 4294967296 := by
  have trunc (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [BitVec.getElem_signExtend, hj, show j < 64 by omega]
  unfold increment genValue
  rw [trunc, readLE_mapped a s v 4 fit]
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (by
    have h := (mappedBytes (mapping a s) v 4).isLt
    omega : (mappedBytes (mapping a s) v 4).toNat < 2^64)]
  exact Nat.mod_mod_of_dvd _ (by decide)
private theorem header_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (s : RAMMachine) (slot q : Nat) (fit : slot + 8 ≤ 2^64)
    (genScope : siteWrite (key load.actualEntry a) (BitVec.ofNat 64 slot) 4)
    (usedScope : siteWrite (key load.actualEntry a) (BitVec.ofNat 64 (slot + 4)) 4) :
    bytes a (header a s (BitVec.ofNat 64 slot)) q =
      if slot ≤ q ∧ q < slot + 8 then liveHeader (readLE (bytes a s) slot 4) (q - slot)
      else bytes a s q := by
  let v := BitVec.ofNat 64 slot
  have slotLt : slot < 2^64 := by omega
  have addr : v.toNat = slot := by simp [v, Nat.mod_eq_of_lt slotLt]
  have access : v.toNat + 4 ≤ 2^64 := by omega
  have gen := genNat a s v access
  rw [addr] at gen
  unfold header
  rw [show BitVec.ofNat 64 slot + 4#64 = BitVec.ofNat 64 (slot + 4) from (BitVec.ofNat_add _ _).symm,
    patch_bytes e _ _ 4 (by decide) _ (by omega) usedScope,
    patch_bytes e _ _ 4 (by decide) _ (by omega) genScope]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  by_cases hi : slot + 4 ≤ q ∧ q < slot + 8
  · rw [if_pos hi, if_pos (show slot ≤ q ∧ q < slot + 8 by omega)]
    have d : ¬ q - slot < 4 := by omega
    by_cases same : q = slot + 4
    · subst q
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE]
    · have zero : UInt8.ofBitVec ((1#32 >>> (8 * (q - (slot + 4)))).setWidth 8) = 0 := by
        apply UInt8.toNat_inj.mp
        change (1#32 >>> (8 * (q - (slot + 4)))).toNat % 2^8 = 0
        rw [BitVec.toNat_ushiftRight]
        change (1 >>> (8 * (q - (slot + 4)))) % 2^8 = 0
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
            (Nat.pow_le_pow_right (by decide) (by omega))
      change UInt8.ofBitVec ((1#32 >>> (8 * (q - (slot + 4)))).setWidth 8) = _
      rw [zero]
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE, d, show q - slot ≠ 4 by omega]
  · rw [if_neg hi]
    by_cases lo : slot ≤ q ∧ q < slot + 4
    · rw [if_pos lo, if_pos (show slot ≤ q ∧ q < slot + 8 by omega)]
      unfold liveHeader
      rw [← gen, toLE_shift 4 32 ((increment (genValue a s v)).setWidth 32) (q - slot) (by omega)]
      simp [show q - slot ≠ 4 by omega]
      rfl
    · simp [lo, show ¬ (slot ≤ q ∧ q < slot + 8) by omega]

theorem finalMemory_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (p : Public) (pub : p = key load.actualEntry a)
    (sel : p.selected = select (tableBytes (bytes a a.initial) p.table.toNat) p.count p.stride) :
    bytes a (finalMemory a p) = referenceBytes (bytes a a.initial) p := by
  have leases : Leases p imageBytes.length 0 := pub ▸ e.leases
  cases selection : p.selected with
  | none => funext q; simp [finalMemory, referenceBytes, selection]
  | some offset =>
    obtain ⟨i, loc, bound, endFit⟩ := selectedExtent (bytes a a.initial) sel selection
    let slot := p.table.toNat + offset
    let out := p.output.toNat
    have tableValid := leases.valid p.tableRegion (by simp)
    have room : slot + p.stride ≤ 2^64 := by
      unfold Region.Valid at tableValid
      change p.table.toNat + p.tableRegion.size ≤ 2^64 at tableValid
      dsimp [slot]
      omega
    have outFit : out + 8 ≤ 2^64 := leases.valid p.outputRegion (by simp)
    have strides := supportedStride_words leases.stride
    have span : 8 * (p.stride / 8 - 1 + 1) = p.stride := by omega
    have offsetFit : offset < 2^64 := by dsimp [slot] at room; omega
    have slotEq : p.table + BitVec.ofNat 64 offset = BitVec.ofNat 64 slot := by
      unfold slot
      rw [BitVec.ofNat_add]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    funext q
    simp only [finalMemory, selection, successMemory]
    have outEq : p.output = BitVec.ofNat 64 out := by
      apply BitVec.eq_of_toNat_eq
      simp [out]
    have outputScope : siteWrite (key load.actualEntry a) (BitVec.ofNat 64 out) 8 :=
      pub ▸ Or.inl ⟨outEq.symm, rfl⟩
    have slotAddress (k : Nat) : BitVec.ofNat 64 (slot + k) =
        p.table + BitVec.ofNat 64 (i * p.stride + k) := by
      rw [BitVec.ofNat_add, ← slotEq, loc, BitVec.ofNat_add, BitVec.add_assoc]
    have headerScope (k : Nat) (h : k = 0 ∨ k = 4) :
        siteWrite (key load.actualEntry a) (BitVec.ofNat 64 (slot + k)) 4 :=
      pub ▸ Or.inr ⟨i, bound, 0, by omega, k, h, rfl, slotAddress k⟩
    have bodyScope (j : Nat) (positive : 1 ≤ j) (small : j ≤ p.stride / 8 - 1) :
        siteWrite (key load.actualEntry a) (BitVec.ofNat 64 (slot + 8 * j)) 8 :=
      pub ▸ Or.inr ⟨i, bound, j, by omega, by
        rw [if_neg (by omega : j ≠ 0)]
        exact ⟨rfl, slotAddress (8 * j)⟩⟩
    rw [slotEq, outEq, patch_bytes e _ _ 8 (by decide) _ outFit outputScope]
    unfold referenceBytes
    rw [selection]
    dsimp only

    by_cases outputHit : out ≤ q ∧ q < out + 8
    · have h : p.output.toNat ≤ q ∧ q < p.output.toNat + 8 := outputHit
      rw [if_pos outputHit, if_pos h]
      have byte := toLE_shift 8 64 (BitVec.ofNat 64 offset) (q - out) (show q - out < 8 by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFit] at byte
      exact byte.symm
    · have h : ¬ (p.output.toNat ≤ q ∧ q < p.output.toNat + 8) := outputHit
      rw [if_neg outputHit, if_neg h]
      have zeroEq := zero_slot_bytes e (header a a.initial (BitVec.ofNat 64 slot))
        slot (p.stride / 8 - 1) q (by rw [span]; exact room) bodyScope
      rw [zeroEq, span, header_bytes e _ _ _ (by omega) (by simpa only [Nat.add_zero] using headerScope 0 (Or.inl rfl)) (headerScope 4 (Or.inr rfl))]
      have ng : readLE (tableBytes (bytes a a.initial) p.table.toNat) offset 4 = readLE (bytes a a.initial) slot 4 := by
        simp only [readLE, tableBytes, slot, Nat.add_assoc]
      have address : q - slot = q - p.table.toNat - offset := by dsimp [slot]; omega
      by_cases state : p.table.toNat ≤ q ∧ q < p.table.toNat + p.tableRegion.size
      · rw [if_pos state]
        unfold byteAfter
        dsimp only

        by_cases selHit : offset ≤ q - p.table.toNat ∧ q - p.table.toNat < offset + p.stride
        · rw [if_pos selHit, ng, ← address]
          by_cases body : slot + 8 ≤ q
          · rw [if_pos ⟨body, by dsimp [slot]; omega⟩]
            have d : ¬ q - slot < 4 := by omega
            simp [liveHeader, EthLib.Base.ByteOrder.toLE, Vector.getD, d, show q - slot ≠ 4 by omega]
          · rw [if_neg (by omega), if_pos (by dsimp [slot] at *; omega)]
        · rw [if_neg selHit]
          simp [show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
            show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega,
            tableBytes, Nat.add_sub_of_le state.1]
      · simp [state, show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
          show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega]

end Quic.AllocSlot.RISCV64
