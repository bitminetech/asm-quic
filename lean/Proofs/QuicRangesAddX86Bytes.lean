import Expected.QuicRangesAddX86_64
import Proofs.QuicRangesAddByteOrder

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline

/-- Read a reference word directly from the eight bytes used by x86-64 MOV. -/
theorem readWord_machine (m : Mem) (addr : Nat) (fits : addr + 8 ≤ 2 ^ 64) :
    readWord (memoryBytes m) addr = m.readSize .q (BitVec.ofNat 64 addr) := by
  have byte (i : Fin 8) :
      memoryBytes m (addr + i.val) =
        UInt8.ofBitVec (m.read (BitVec.ofNat 64 addr + BitVec.ofNat 64 i.val)) := by
    have inside : addr + i.val < 2 ^ 64 := by have := i.isLt; omega
    simp [memoryBytes, inside, BitVec.ofNat_add]
  unfold readWord
  simp only [byte]
  rw [littleEndian64, Mem.readSize]
  simp only [Size.bytes, Mem.readN, BitVec.add_assoc]
  let p := BitVec.ofNat 64 addr
  let b : Nat → BitVec 8
    | 0 => m.read p
    | i + 1 => m.read (p + BitVec.ofNat 64 (i + 1))
  conv => lhs; change b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ m.read (p + 0#64)
  rw [BitVec.add_zero]
  let push (v : Val) (i : Nat) := (v <<< (8 : Nat)) ||| (b i).setWidth 64
  change b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 =
    push (push (push (push (push (push (push (push 0#64 7) 6) 5) 4) 3) 2) 1) 0
  simp only [push, BitVec.zero_shiftLeft, BitVec.zero_or,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

theorem requestAt_machine (m : Mem) (addr : Nat) (fits : addr + 24 ≤ 2 ^ 64) :
    requestAt (memoryBytes m) addr =
      ⟨⟨m.readSize .q (BitVec.ofNat 64 addr), m.readSize .q (BitVec.ofNat 64 addr + 8)⟩,
        (m.readSize .q (BitVec.ofNat 64 addr + 16)).toNat⟩ := by
  simp only [requestAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 16 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem entryAt_machine (m : Mem) (addr : Nat) (fits : addr + 16 ≤ 2 ^ 64) :
    entryAt (memoryBytes m) addr =
      ⟨m.readSize .q (BitVec.ofNat 64 addr), m.readSize .q (BitVec.ofNat 64 addr + 8)⟩ := by
  simp only [entryAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem count_machine (m : Mem) (addr : Nat) (representable : addr < 2 ^ 64) :
    RangesRemove.count (memoryBytes m) addr = (m.read (BitVec.ofNat 64 addr)).toNat := by
  simp [RangesRemove.count, memoryBytes, representable]

theorem active_machine (m : Mem) (addr : Nat)
    (fits : addr + RangesRemove.listSize (RangesRemove.count (memoryBytes m) addr) ≤ 2 ^ 64) :
    active (memoryBytes m) addr =
      (List.range (m.read (BitVec.ofNat 64 addr)).toNat).map (fun i =>
        let slot := BitVec.ofNat 64 (RangesRemove.slotAddress addr i)
        ⟨m.readSize .q slot, m.readSize .q (slot + 8)⟩) := by
  have representable : addr < 2 ^ 64 := by
    simp [RangesRemove.listSize] at fits
    omega
  unfold active
  conv => rhs; rw [← count_machine m addr representable]
  apply List.map_congr_left
  intro i member
  apply entryAt_machine
  have before := List.mem_range.mp member
  simp [RangesRemove.slotAddress, RangesRemove.listSize] at fits ⊢
  omega

private theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have eq : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      rw [BitVec.add_assoc, BitVec.add_comm (1 : Val)]
    rw [eq]
    exact apart (i+1) (by omega)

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

private theorem writeN_bytes (m : Mem) (a : Nat) (v : Val) (n : Nat) (small : n ≤ 8)
    (valid : a+n ≤ 2^64) (q : Nat) :
    memoryBytes (m.writeN (BitVec.ofNat 64 a) v n) q =
      if a ≤ q ∧ q < a+n then UInt8.ofBitVec ((v >>> (8*(q-a))).setWidth 8) else memoryBytes m q := by
  by_cases inside : a ≤ q ∧ q < a+n
  · have fit : q < 2^64 := by omega
    rw [if_pos inside]
    unfold memoryBytes
    rw [if_pos fit, show BitVec.ofNat 64 q = BitVec.ofNat 64 a + BitVec.ofNat 64 (q-a) by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le inside.1]]
    rw [writeN_byte _ _ _ _ _ (by omega) small]
  · rw [if_neg inside]
    unfold memoryBytes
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

theorem writeWord_machine (m : Mem) (addr : Nat) (v : Val) (fits : addr + 8 ≤ 2 ^ 64) :
    memoryBytes (m.writeSize .q (BitVec.ofNat 64 addr) v) =
      fun q => if addr ≤ q ∧ q < addr + 8 then (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD (q-addr) 0
      else memoryBytes m q := by
  funext q
  rw [Mem.writeSize]
  change memoryBytes (m.writeN (BitVec.ofNat 64 addr) v 8) q = _
  rw [writeN_bytes m addr v 8 (by decide) fits]
  by_cases inside : addr ≤ q ∧ q < addr + 8
  · rw [if_pos inside, if_pos inside, littleEndian_byte _ _ (by omega)]
    rfl
  · simp [inside]

/-- A byte store uses the low eight bits and changes only the count address. -/
theorem writeByte_machine (m : Mem) (addr : Nat) (value : Val) (fits : addr < 2^64) :
    memoryBytes (m.writeSize .b (BitVec.ofNat 64 addr) value) =
      fun q => if q = addr then UInt8.ofBitVec (value.setWidth 8) else memoryBytes m q := by
  funext q
  rw [Mem.writeSize]
  change memoryBytes (m.writeN (BitVec.ofNat 64 addr) value 1) q = _
  rw [writeN_bytes m addr value 1 (by decide) (by omega)]
  by_cases equal : q = addr
  · subst q
    simp
  · rw [if_neg equal, if_neg (by omega)]

/-- Byte equality for addresses outside a store footprint transports a complete instruction image. -/
theorem image_of_bytes {base : Val} {m new : Mem} (imageLoaded : HasImage base m)
    (unchanged : ∀ i < image.length,
      memoryBytes new (address base i).toNat = memoryBytes m (address base i).toNat) :
    HasImage base new := by
  intro i hi
  have eq := unchanged i hi
  unfold memoryBytes at eq
  rw [if_pos (BitVec.isLt _), if_pos (BitVec.isLt _)] at eq
  simp only [BitVec.ofNat_toNat] at eq
  simpa using (congrArg UInt8.toBitVec eq).trans (imageLoaded i hi)

theorem readSize_of_bytes {m new : Mem} (a : Val) (width : Size)
    (unchanged : ∀ i < width.bytes,
      memoryBytes new (a + BitVec.ofNat 64 i).toNat = memoryBytes m (a + BitVec.ofNat 64 i).toNat) :
    new.readSize width a = m.readSize width a := by
  have words {p : Val} {n : Nat} (eq : ∀ i < n, new.read (p + BitVec.ofNat 64 i) =
      m.read (p + BitVec.ofNat 64 i)) : new.readN p n = m.readN p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have head : new.read p = m.read p := by simpa using eq 0 (by omega)
      rw [Mem.readN, Mem.readN, head, ih]
      intro i hi
      have ptr : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add]
        change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
        rw [BitVec.add_assoc, BitVec.add_comm (1 : Val)]
      rw [ptr]
      exact eq (i + 1) (by omega)
  unfold Mem.readSize
  apply words
  intro i hi
  have eq := unchanged i hi
  unfold memoryBytes at eq
  rw [if_pos (BitVec.isLt _), if_pos (BitVec.isLt _)] at eq
  simp only [BitVec.ofNat_toNat] at eq
  simpa using congrArg UInt8.toBitVec eq

private theorem extract_read_byte (m : Mem) (a : Val) (i : Nat) (small : i < 8) :
    (m.readSize .q a).extractLsb' (8 * i) 8 = m.read (a + BitVec.ofNat 64 i) := by
  have concat_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (k : Nat) (bound : k < 8) :
      (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8*k) 8 =
        ([b0, b1, b2, b3, b4, b5, b6, b7].getD k 0) := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;> bv_decide
  let byte (k : Nat) := m.read (a + BitVec.ofNat 64 k)
  have assembled : m.readSize .q a = byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++
      byte 3 ++ byte 2 ++ byte 1 ++ byte 0 := by
    simp only [Mem.readSize, Size.bytes, Mem.readN, BitVec.add_assoc]
    let push (v : Val) (k : Nat) := (v <<< (8 : Nat)) ||| (byte k).setWidth 64
    have low : m.read a = byte 0 := by simp [byte]
    rw [low]
    change push (push (push (push (push (push (push (push 0#64 7) 6) 5) 4) 3) 2) 1) 0 = _
    simp only [push, BitVec.zero_shiftLeft, BitVec.zero_or,
      ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]
  rw [assembled, concat_eq _ _ _ _ _ _ _ _ i small]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem copyWord_bytes (m : Mem) (source target : Nat)
    (sourceFits : source + 8 ≤ 2^64) (targetFits : target + 8 ≤ 2^64) :
    memoryBytes (m.writeSize .q (BitVec.ofNat 64 target)
      (m.readSize .q (BitVec.ofNat 64 source))) = fun a =>
      if target ≤ a ∧ a < target + 8 then memoryBytes m (source + (a - target))
      else memoryBytes m a := by
  rw [writeWord_machine _ _ _ targetFits]
  funext a
  by_cases within : target ≤ a ∧ a < target + 8
  · rw [if_pos within, if_pos within, littleEndian_byte _ _ (by omega), extract_read_byte _ _ _ (by omega)]
    simp [memoryBytes, show source + (a - target) < 2^64 by omega, BitVec.ofNat_add]
  · rw [if_neg within, if_neg within]

theorem copySlot_bytes (m : Mem) (source target : Nat)
    (sourceFits : source + 16 ≤ 2^64) (targetFits : target + 16 ≤ 2^64) :
    let m1 := m.writeSize .q (BitVec.ofNat 64 target) (m.readSize .q (BitVec.ofNat 64 source))
    let m2 := m1.writeSize .q (BitVec.ofNat 64 (target + 8))
      (m.readSize .q (BitVec.ofNat 64 (source + 8)))
    memoryBytes m2 = fun a =>
      if target ≤ a ∧ a < target + 16 then memoryBytes m (source + (a - target))
      else memoryBytes m a := by
  dsimp only
  rw [writeWord_machine _ _ _ (by omega), copyWord_bytes _ _ _ (by omega) (by omega)]
  funext a
  by_cases upper : target + 8 ≤ a ∧ a < target + 8 + 8
  · have inside : target ≤ a ∧ a < target + 16 := by omega
    simp only [if_pos upper, if_pos inside]
    rw [littleEndian_byte _ _ (by omega), extract_read_byte _ _ _ (by omega)]
    have eq : source + (a - target) = source + 8 + (a - (target + 8)) := by omega
    simp [memoryBytes, eq, show source + 8 + (a - (target + 8)) < 2^64 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [if_neg upper]
    by_cases lower : target ≤ a ∧ a < target + 8
    · simp only [if_pos lower, if_pos (show target ≤ a ∧ a < target + 16 by omega)]
    · simp only [if_neg lower, if_neg (show ¬ (target ≤ a ∧ a < target + 16) by omega)]

theorem image_writeWord_of_loans {base : Val} {m : Mem} (loaded : HasImage base m)
    (rows : Region) (valid : (Region.mk base image.length).Valid)
    (apart : rows.Disjoint ⟨base, image.length⟩)
    (target : Nat) (low : rows.base.toNat ≤ target) (high : target + 8 ≤ rows.base.toNat + rows.size)
    (fits : target + 8 ≤ 2^64) (v : Val) :
    HasImage base (m.writeSize .q (BitVec.ofNat 64 target) v) := by
  apply image_of_bytes loaded
  intro i hi
  have codeLimit : base.toNat + image.length ≤ 2^64 := valid
  have addr : (address base i).toNat = base.toNat + i := by
    simp [address, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : base.toNat + i < 2^64)]
  have outside : ¬ (target ≤ (address base i).toNat ∧ (address base i).toNat < target + 8) := by
    intro h
    apply apart (address base i)
    · change rows.base.toNat ≤ (address base i).toNat ∧
        (address base i).toNat < rows.base.toNat + rows.size
      omega
    · change base.toNat ≤ (address base i).toNat ∧
        (address base i).toNat < base.toNat + image.length
      omega
  rw [writeWord_machine _ _ _ fits]
  simp only [if_neg outside]

theorem readWord_after_disjoint_write (m : Mem) (source target : Nat) (v : Val)
    (sourceFits : source + 8 ≤ 2^64) (targetFits : target + 8 ≤ 2^64)
    (disjoint : source + 8 ≤ target ∨ target + 8 ≤ source) :
    (m.writeSize .q (BitVec.ofNat 64 target) v).readSize .q (BitVec.ofNat 64 source) =
      m.readSize .q (BitVec.ofNat 64 source) := by
  apply readSize_of_bytes
  intro i hi
  change i < 8 at hi
  have addr : (BitVec.ofNat 64 source + BitVec.ofNat 64 i).toNat = source + i := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [addr, writeWord_machine _ _ _ targetFits]
  have outside : ¬ (target ≤ source + i ∧ source + i < target + 8) := by
    rcases disjoint with d | d <;> omega
  simp only [if_neg outside]

end Quic.RangesAdd.X86_64
