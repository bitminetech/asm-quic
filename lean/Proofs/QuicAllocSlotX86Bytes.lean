import Proofs.QuicAllocSlotX86Run

namespace Quic.AllocSlot.X86_64

open X86 Quic.Baseline Registered

private theorem writeN_byte (m : Mem) : ∀ (n : Nat) (a v : Val) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8*k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n+1, a, v, k, hk, hn => by
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read
      (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a by simp, writeN_other, Mem.read_write_same]
      · simp
      · intro j hj eq
        have room : j+1 < 2^64 := by omega
        have atZero : BitVec.ofNat 64 (j+1) = 0 := by
          rw [BitVec.ofNat_add]
          bv_omega
        have nv := congrArg BitVec.toNat atZero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt room] at nv
        contradiction
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k+1) = a+1+BitVec.ofNat 64 k by bv_omega,
        writeN_byte _ n (a+1) (v >>> (8 : Nat)) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

theorem writeN_bytes (m : Mem) (a : Nat) (v : Val) (n : Nat) (small : n ≤ 8)
    (valid : a+n ≤ 2^64) (q : Nat) :
    bytes (m.writeN (BitVec.ofNat 64 a) v n) q =
      if a ≤ q ∧ q < a+n then UInt8.ofBitVec ((v >>> (8*(q-a))).setWidth 8) else bytes m q := by
  by_cases inside : a ≤ q ∧ q < a+n
  · have fit : q < 2^64 := by omega
    rw [if_pos inside]
    unfold bytes
    rw [if_pos fit, show BitVec.ofNat 64 q = BitVec.ofNat 64 a + BitVec.ofNat 64 (q-a) by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le inside.1]]
    rw [writeN_byte _ _ _ _ _ (by omega) small]
  · rw [if_neg inside]
    unfold bytes
    split
    · rename_i fit
      congr 1
      apply writeN_other
      intro i hi eq
      rw [← BitVec.ofNat_add] at eq
      have claim := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
        Nat.mod_eq_of_lt (by omega : a+i < 2^64)] at claim
      omega
    · rfl

theorem write4_bytes (m : Mem) (a : Nat) (v : Val) (q : Nat) (valid : a+4 ≤ 2^64) :
    bytes (m.writeSize .d (BitVec.ofNat 64 a) v) q =
      if a ≤ q ∧ q < a+4 then UInt8.ofBitVec ((v >>> (8*(q-a))).setWidth 8) else bytes m q :=
  writeN_bytes m a v 4 (by decide) valid q

theorem write8_bytes (m : Mem) (a : Nat) (v : Val) (q : Nat) (valid : a+8 ≤ 2^64) :
    bytes (m.writeSize .q (BitVec.ofNat 64 a) v) q =
      if a ≤ q ∧ q < a+8 then UInt8.ofBitVec ((v >>> (8*(q-a))).setWidth 8) else bytes m q :=
  writeN_bytes m a v 8 (by decide) valid q

theorem toLE_shift (w : Nat) (v : Val) (j : Nat) (h : j < w) :
    (EthLib.Base.ByteOrder.toLE w v.toNat).getD j 0 =
      UInt8.ofBitVec ((v >>> (8*j)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

private theorem zero_slot_bytes (m : Mem) (slot n q : Nat)
    (fit : slot + 8*(n+1) ≤ 2^64) :
    bytes (zeroWords (BitVec.ofNat 64 slot) n m) q =
      if slot+8 ≤ q ∧ q < slot+8*(n+1) then 0 else bytes m q := by
  induction n generalizing m with
  | zero => simp [zeroWords, show ¬ (slot+8 ≤ q ∧ q < slot+8) by omega]
  | succ n ih =>
    have ok : slot + 8*(n+1) + 8 ≤ 2^64 := by omega
    unfold zeroWords
    rw [← BitVec.ofNat_add, ih _ (by omega), write8_bytes _ _ _ _ ok]
    by_cases inside : slot+8 ≤ q ∧ q < slot+8*(n+1)
    · simp [inside, show slot+8 ≤ q ∧ q < slot+8*(n+1+1) by omega]
    · rw [if_neg inside]
      by_cases last : slot+8*(n+1) ≤ q ∧ q < slot+8*(n+1)+8
      · simp [last, show slot+8 ≤ q ∧ q < slot+8*(n+1+1) by omega]
      · simp [last, show ¬ (slot+8 ≤ q ∧ q < slot+8*(n+1+1)) by omega]

private theorem genNat (m : Mem) (a : Val) (fit : a.toNat+4 ≤ 2^64) :
    (genValue m a).toNat = ((m.readSize .d a).toNat + 1) % 4294967296 := by
  unfold genValue
  rw [dword m a fit, dword m a fit]
  simp only [Flags.addResult, Value.trunc, Size.mask, BitVec.and_assoc, BitVec.and_self]
  rw [BitVec.toNat_and, BitVec.toNat_add]
  change (((m.readSize .d a).toNat + 1) % 2^64) &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]

private theorem header_bytes (m : Mem) (slot q : Nat) (fit : slot+8 ≤ 2^64) :
    bytes (headerMemory m (BitVec.ofNat 64 slot)) q =
      if slot ≤ q ∧ q < slot+8 then liveHeader (readLE (bytes m) slot 4) (q-slot)
      else bytes m q := by
  let a := BitVec.ofNat 64 slot
  have slotLt : slot < 2^64 := by omega
  have addr : a.toNat = slot := by simp [a, Nat.mod_eq_of_lt slotLt]
  have access : a.toNat+4 ≤ 2^64 := by omega
  have raw := le4 m a access
  rw [addr] at raw
  have gen := genNat m a access
  rw [← raw] at gen
  unfold headerMemory
  rw [show BitVec.ofNat 64 slot+4 = BitVec.ofNat 64 (slot+4) from (BitVec.ofNat_add _ _).symm,
    write4_bytes _ _ _ _ (by omega), write4_bytes _ _ _ _ (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  by_cases hi : slot+4 ≤ q ∧ q < slot+8
  · rw [if_pos hi, if_pos (show slot ≤ q ∧ q < slot+8 by omega)]
    have d : ¬ q-slot < 4 := by omega
    by_cases same : q = slot+4
    · subst q
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE]
    · have zero : UInt8.ofBitVec ((1#64 >>> (8*(q-(slot+4)))).setWidth 8) = 0 := by
        apply UInt8.toNat_inj.mp
        change (1#64 >>> (8*(q-(slot+4)))).toNat % 2^8 = 0
        rw [BitVec.toNat_ushiftRight]
        change (1 >>> (8*(q-(slot+4)))) % 2^8 = 0
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
            (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show (1 : Val) = 1#64 from rfl, zero]
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE, d, show q-slot ≠ 4 by omega]
  · rw [if_neg hi]
    by_cases lo : slot ≤ q ∧ q < slot+4
    · rw [if_pos lo, if_pos (show slot ≤ q ∧ q < slot+8 by omega)]
      unfold liveHeader
      rw [← gen, toLE_shift 4 (genValue m a) (q-slot) (by omega)]
      simp [show q-slot ≠ 4 by omega]
      rfl
    · simp [lo, show ¬ (slot ≤ q ∧ q < slot+8) by omega]

theorem finalMemory_bytes (p : Public) (m : Mem)
    (leases : Leases p image.length 8)
    (sel : p.selected = select (tableBytes (bytes m) p.table.toNat) p.count p.stride) :
    bytes (finalMemory p m) = referenceBytes (bytes m) p := by
  cases selection : p.selected with
  | none => funext q; simp [finalMemory, referenceBytes, selection]
  | some offset =>
    obtain ⟨i, loc, bound, endFit⟩ := selectedExtent (bytes m) sel selection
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
    rw [slotEq, outEq, write8_bytes _ _ _ _ outFit]
    unfold referenceBytes
    rw [selection]
    dsimp only

    by_cases outputHit : out ≤ q ∧ q < out + 8
    · have h : p.output.toNat ≤ q ∧ q < p.output.toNat + 8 := outputHit
      rw [if_pos outputHit, if_pos h]
      have byte := toLE_shift 8 (BitVec.ofNat 64 offset) (q-out) (show q-out < 8 by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFit] at byte
      exact byte.symm
    · have h : ¬ (p.output.toNat ≤ q ∧ q < p.output.toNat + 8) := outputHit
      rw [if_neg outputHit, if_neg h]
      have zeroEq := zero_slot_bytes (headerMemory m (BitVec.ofNat 64 slot))
        slot (p.stride / 8 - 1) q (by rw [span]; exact room)
      rw [zeroEq, span, header_bytes _ _ _ (by omega)]
      have ng : readLE (tableBytes (bytes m) p.table.toNat) offset 4 = readLE (bytes m) slot 4 := by
        simp only [readLE, tableBytes, slot, Nat.add_assoc]
      have address : q - slot = q - p.table.toNat - offset := by dsimp [slot]; omega
      by_cases state : p.table.toNat ≤ q ∧ q < p.table.toNat + p.tableRegion.size
      · rw [if_pos state]
        unfold byteAfter
        dsimp only

        by_cases selHit : offset ≤ q - p.table.toNat ∧ q - p.table.toNat < offset + p.stride
        · rw [if_pos selHit, ng, ← address]
          by_cases body : slot+8 ≤ q
          · rw [if_pos ⟨body, by dsimp [slot]; omega⟩]
            have d : ¬ q-slot < 4 := by omega
            simp [liveHeader, EthLib.Base.ByteOrder.toLE, Vector.getD, d, show q-slot ≠ 4 by omega]
          · rw [if_neg (by omega), if_pos (by dsimp [slot] at *; omega)]
        · rw [if_neg selHit]
          simp [show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
            show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega,
            tableBytes, Nat.add_sub_of_le state.1]
      · simp [state, show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
          show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega]

end Quic.AllocSlot.X86_64
