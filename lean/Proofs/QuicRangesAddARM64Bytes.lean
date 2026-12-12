import Expected.QuicRangesAddARM64
import Proofs.QuicRangesAddByteOrder
import Std.Tactic.BVDecide

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline
open Quic.RangesAdd.Registered (Word)

/-- Read a reference word directly from the eight bytes used by ARM64 LDR. -/
theorem readWord_machine (m : Memory) (addr : Nat) (fits : addr + 8 ≤ 2 ^ 64) :
    readWord (memoryBytes m) addr = m.read64 (BitVec.ofNat 64 addr) := by
  have byte (i : Fin 8) :
      memoryBytes m (addr + i.val) =
        UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 addr + BitVec.ofNat 64 i.val)) := by
    have inside : addr + i.val < 2 ^ 64 := by have := i.isLt; omega
    simp [memoryBytes, inside, BitVec.ofNat_add]
  unfold readWord
  simp only [byte]
  rw [littleEndian64]
  rfl

theorem requestAt_machine (m : Memory) (addr : Nat) (fits : addr + 24 ≤ 2 ^ 64) :
    requestAt (memoryBytes m) addr =
      ⟨⟨m.read64 (BitVec.ofNat 64 addr), m.read64 (BitVec.ofNat 64 addr + 8)⟩,
        (m.read64 (BitVec.ofNat 64 addr + 16)).toNat⟩ := by
  simp only [requestAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 16 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem entryAt_machine (m : Memory) (addr : Nat) (fits : addr + 16 ≤ 2 ^ 64) :
    entryAt (memoryBytes m) addr =
      ⟨m.read64 (BitVec.ofNat 64 addr), m.read64 (BitVec.ofNat 64 addr + 8)⟩ := by
  simp only [entryAt, readWord_machine _ _ (show addr + 8 ≤ 2 ^ 64 by omega),
    readWord_machine _ _ (show addr + 8 + 8 ≤ 2 ^ 64 by omega), BitVec.ofNat_add]
  rfl

theorem count_machine (m : Memory) (addr : Nat) (representable : addr < 2 ^ 64) :
    RangesRemove.count (memoryBytes m) addr = (m.read8 (BitVec.ofNat 64 addr)).toNat := by
  simp [RangesRemove.count, memoryBytes, representable]

theorem active_machine (m : Memory) (addr : Nat)
    (fits : addr + RangesRemove.listSize (RangesRemove.count (memoryBytes m) addr) ≤ 2 ^ 64) :
    active (memoryBytes m) addr =
      (List.range (m.read8 (BitVec.ofNat 64 addr)).toNat).map (fun i =>
        let slot := BitVec.ofNat 64 (RangesRemove.slotAddress addr i)
        ⟨m.read64 slot, m.read64 (slot + 8)⟩) := by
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

private theorem read8_write8_same (m : Memory) (p : Word) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write64_other (m : Memory) (p q v : Word)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write64 p v).read8 q = m.read8 q := by
  unfold Memory.write64
  rw [read8_write8_other _ _ _ _ (outside 7 (by decide)),
    read8_write8_other _ _ _ _ (outside 6 (by decide)),
    read8_write8_other _ _ _ _ (outside 5 (by decide)),
    read8_write8_other _ _ _ _ (outside 4 (by decide)),
    read8_write8_other _ _ _ _ (outside 3 (by decide)),
    read8_write8_other _ _ _ _ (outside 2 (by decide)),
    read8_write8_other _ _ _ _ (outside 1 (by decide)),
    read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write64_same (m : Memory) (p v : Word) (k : Nat) (lt : k < 8) :
    (m.write64 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp [Memory.write64, read8_write8_same, read8_write8_other, different]

theorem write64_machine (m : Memory) (p : Nat) (v : Word) (fits : p+8 ≤ 2^64) :
    memoryBytes (m.write64 (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD (q-p) 0 else memoryBytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have byteIdx : q - p < 8 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold memoryBytes
    rw [if_pos (by omega), addr, read8_write64_same _ _ _ _ byteIdx, littleEndian_byte _ _ byteIdx]
  · rw [if_neg written]
    unfold memoryBytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read8_write64_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable, Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

theorem write8_machine (m : Memory) (p : Nat) (v : BitVec 8) (fits : p < 2 ^ 64) :
    memoryBytes (m.write8 (BitVec.ofNat 64 p) v) =
      fun q => if q = p then UInt8.ofBitVec v else memoryBytes m q := by
  funext q
  by_cases eq : q = p
  · subst q
    simp [memoryBytes, fits, read8_write8_same]
  · by_cases representable : q < 2 ^ 64
    · have distinct : BitVec.ofNat 64 q ≠ BitVec.ofNat 64 p := by
        intro same
        apply eq
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt representable] using
          congrArg BitVec.toNat same
      simp [memoryBytes, representable, eq, read8_write8_other, distinct]
    · simp [memoryBytes, representable, eq]

/-- The three final stores update the count and the two words of the selected slot. -/
theorem final_stores_bytes (m : Memory) (base slot : Nat) (v : Interval) (count : BitVec 8)
    (interior : base < slot) (fits : slot + 16 ≤ 2 ^ 64) :
    let writtenStart := m.write64 (BitVec.ofNat 64 slot) v.start
    let writtenStop := writtenStart.write64 (BitVec.ofNat 64 (slot + 8)) v.stop
    memoryBytes (writtenStop.write8 (BitVec.ofNat 64 base) count) =
      fun q => if q = base then UInt8.ofBitVec count
        else if slot ≤ q ∧ q < slot + 8 then (EthLib.Base.ByteOrder.toLE 8 v.start.toNat).getD (q-slot) 0
        else if slot + 8 ≤ q ∧ q < slot + 16 then (EthLib.Base.ByteOrder.toLE 8 v.stop.toNat).getD (q-slot-8) 0
        else memoryBytes m q := by
  dsimp only
  rw [write8_machine _ _ _ (by omega), write64_machine _ _ _ (by omega),
    write64_machine _ _ _ (by omega)]
  funext q
  by_cases inStart : slot ≤ q ∧ q < slot + 8
  · have outside : ¬ (slot + 8 ≤ q ∧ q < slot + 8 + 8) := by omega
    simp [inStart, outside]
  · have stopLen : slot + 8 + 8 = slot + 16 := by omega
    simp [inStart, stopLen, Nat.sub_add_eq]

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

@[simp] theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at h ⊢
  refine ⟨h.1, ?_⟩
  have noLazy := h.2
  clear h
  induction n generalizing q with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at *
    refine ⟨?_, ih _ noLazy.2⟩
    by_cases eq : q = a
    · subst q
      cases raw : m.rawPerm a <;> simp [Memory.isLazyFree, Memory.write8, raw]
    · simpa [Memory.isLazyFree, Memory.write8, eq] using noLazy.1

theorem readable_write64 (m : Memory) (a q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 a v).canRead q n = true := by
  unfold Memory.write64
  repeat apply readable_write8
  exact h

private theorem read64_byte (m : Memory) (p : Word) (k : Nat) (lt : k < 8) :
    (m.read64 p).extractLsb' (8*k) 8 = m.read8 (p + BitVec.ofNat 64 k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp only [Memory.read64, BitVec.add_zero]
  all_goals
    generalize m.read8 p = b0
    generalize m.read8 (p + 1#64) = b1
    generalize m.read8 (p + 2#64) = b2
    generalize m.read8 (p + 3#64) = b3
    generalize m.read8 (p + 4#64) = b4
    generalize m.read8 (p + 5#64) = b5
    generalize m.read8 (p + 6#64) = b6
    generalize m.read8 (p + 7#64) = b7
    bv_decide

private theorem load_word_byte (m : Memory) (p k : Nat) (inside : k < 8) (fits : p + 8 ≤ 2 ^ 64) :
    (EthLib.Base.ByteOrder.toLE 8 (m.read64 (BitVec.ofNat 64 p)).toNat).getD k 0 =
      memoryBytes m (p + k) := by
  rw [littleEndian_byte _ _ inside, read64_byte _ _ _ inside]
  simp [memoryBytes, show p + k < 2^64 by omega, BitVec.ofNat_add]

/-- Copying a slot snapshots both source words, including when source equals destination. -/
theorem copy_slot_bytes (m : Memory) (source target : Nat)
    (sourceFits : source + 16 ≤ 2^64) (targetFits : target + 16 ≤ 2^64) :
    let lower := m.read64 (BitVec.ofNat 64 source)
    let upper := m.read64 (BitVec.ofNat 64 (source + 8))
    memoryBytes ((m.write64 (BitVec.ofNat 64 target) lower).write64
        (BitVec.ofNat 64 (target + 8)) upper) =
      fun q => if target ≤ q ∧ q < target + 16 then memoryBytes m (source + (q-target))
        else memoryBytes m q := by
  dsimp only
  rw [write64_machine _ _ _ (by omega), write64_machine _ _ _ (by omega)]
  funext q
  by_cases low : target ≤ q ∧ q < target + 8
  · have high : ¬ (target + 8 ≤ q ∧ q < target + 8 + 8) := by omega
    simp only [if_neg high, if_pos low, if_pos (show target ≤ q ∧ q < target + 16 by omega)]
    exact load_word_byte m source (q-target) (by omega) (by omega)
  · by_cases high : target + 8 ≤ q ∧ q < target + 8 + 8
    · simp only [if_pos high, if_pos (show target ≤ q ∧ q < target + 16 by omega)]
      rw [load_word_byte _ _ _ (by omega) (by omega)]
      congr 1
      omega
    · simp [low, high, show ¬ (target ≤ q ∧ q < target + 16) by omega]

/-- A store to a disjoint word leaves a later word load unchanged. -/
theorem read64_after_disjoint_store (m : Memory) (source target : Nat) (v : Word)
    (sourceFits : source + 8 ≤ 2^64) (targetFits : target + 8 ≤ 2^64)
    (disjoint : source + 8 ≤ target ∨ target + 8 ≤ source) :
    (m.write64 (BitVec.ofNat 64 target) v).read64 (BitVec.ofNat 64 source) =
      m.read64 (BitVec.ofNat 64 source) := by
  rw [← readWord_machine _ _ sourceFits, ← readWord_machine _ _ sourceFits]
  have bytes := write64_machine m target v targetFits
  unfold readWord
  rw [bytes]
  congr 2
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have out : ¬ (target ≤ source + i ∧ source + i < target + 8) := by
    rcases disjoint with h | h <;> omega
  rw [if_neg out]

def shiftBytes (before : ByteMemory) (first past : Nat) : ByteMemory :=
  fun a => if first + 16 ≤ a ∧ a < past + 16 then before (a - 16) else before a

/-- Copying the highest remaining slot composes with the rest of a backward shift. -/
theorem backwards_copy_compose (before copied : ByteMemory) (first edge : Nat)
    (hasSlot : first ≤ edge)
    (one : copied = fun a => if edge + 16 ≤ a ∧ a < edge + 32 then before (edge + (a - (edge + 16)))
      else before a) :
    shiftBytes copied first edge = shiftBytes before first (edge + 16) := by
  subst copied
  funext a
  unfold shiftBytes
  by_cases old : first + 16 ≤ a ∧ a < edge + 16
  · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
    have below : ¬ (edge + 16 ≤ a - 16 ∧ a - 16 < edge + 32) := by omega
    simp [old, inside, below]
  · by_cases high : edge + 16 ≤ a ∧ a < edge + 32
    · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
      simp only [if_neg old, if_pos high, if_pos inside, show edge + (a - (edge + 16)) = a - 16 by omega]
    · have outside : ¬ (first + 16 ≤ a ∧ a < edge + 16 + 16) := by omega
      simp [old, high, outside]

def compactBytes (before : ByteMemory) (target source past : Nat) : ByteMemory :=
  fun a => if target ≤ a ∧ a < past then
    before (min (source + 16 * ((a - target) / 16)) (past - 16) + (a - target) % 16)
  else before a

theorem compact_same_cursor (before : ByteMemory) (target n : Nat) :
    compactBytes before target target (target + 16 * n) = before := by
  funext a
  unfold compactBytes
  by_cases within : target ≤ a ∧ a < target + 16 * n
  · rw [if_pos within]
    have chosen : target + 16 * ((a - target) / 16) ≤ target + 16 * n - 16 := by omega
    rw [Nat.min_eq_left chosen]
    apply congrArg before
    omega
  · rw [if_neg within]

/-- Forward compaction composes a slot copy with the unprocessed suffix. -/
theorem compact_copy_compose (before copied : ByteMemory) (target source past : Nat)
    (targetSlot : target + 16 ≤ past) (beforeSource : target + 16 ≤ source)
    (aligned : ∃ slots : Nat, past = target + 16 * slots)
    (one : copied = fun a => if target ≤ a ∧ a < target + 16 then
      before (min source (past - 16) + (a - target)) else before a) :
    compactBytes copied (target + 16) (min source (past - 16) + 16) past =
      compactBytes before target source past := by
  subst copied
  funext a
  unfold compactBytes
  by_cases first : target ≤ a ∧ a < target + 16
  · have all : target ≤ a ∧ a < past := by omega
    have outside : ¬ (target + 16 ≤ a ∧ a < past) := by omega
    have idx : (a - target) / 16 = 0 := by omega
    have byte : (a - target) % 16 = a-target := by omega
    simp only [if_neg outside, if_pos first, if_pos all, idx, byte, Nat.mul_zero, Nat.add_zero]
  · by_cases later : target + 16 ≤ a ∧ a < past
    · have all : target ≤ a ∧ a < past := by omega
      have off : (a - target) / 16 = (a - (target + 16)) / 16 + 1 := by omega
      have byte : (a - target) % 16 = (a - (target + 16)) % 16 := by omega
      have sourceEq :
          min (min source (past - 16) + 16 + 16 * ((a - (target + 16))/16)) (past - 16) =
            min (source + 16 * ((a - target)/16)) (past - 16) := by
        rw [off]
        simp only [Nat.min_def]
        split <;> split <;> split <;> omega
      obtain ⟨slots, endSlot⟩ := aligned
      have safe : target + 16 ≤ past - 16 := by omega
      have sourceOut : ¬ (target ≤ min (source + 16 * ((a-target)/16)) (past - 16)
          + (a-(target+16))%16 ∧ min (source + 16*((a-target)/16)) (past-16)
          + (a-(target+16))%16 < target + 16) := by
        simp only [Nat.min_def]
        split <;> omega
      simp only [if_pos later, if_pos all, sourceEq, if_neg sourceOut, byte]
    · have outside : ¬ (target ≤ a ∧ a < past) := by omega
      simp only [if_neg later, if_neg outside, if_neg first]

def CodeApart (base addr : Word) (width : Nat) : Prop :=
  ∀ i, i < width → ∀ j, j < image.length →
    addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

set_option maxRecDepth 2000 in
theorem image_write8 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 1) (byte : BitVec 8) :
    HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    have bound : i.val < 92 := i.isLt
    have away := apart 0 (by decide) (4 * i.val + j) (by change 4 * i.val + j < 368; omega)
    simpa using away
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp [Memory.canExec, allPerm_write8]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

private theorem apartByte {base pointer : Word} {width : Nat}
    (apart : CodeApart base pointer width) (i : Nat) (hi : i < width) :
    CodeApart base (pointer + BitVec.ofNat 64 i) 1 := by
  intro k hk j hj
  have : k = 0 := by omega
  subst k
  simpa using apart i hi j hj

theorem image_write64 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 8) (value : Word) :
    HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64]
  refine image_write8 ?_ (apartByte apart 7 (by decide)) _
  refine image_write8 ?_ (apartByte apart 6 (by decide)) _
  refine image_write8 ?_ (apartByte apart 5 (by decide)) _
  refine image_write8 ?_ (apartByte apart 4 (by decide)) _
  refine image_write8 ?_ (apartByte apart 3 (by decide)) _
  refine image_write8 ?_ (apartByte apart 2 (by decide)) _
  refine image_write8 ?_ (apartByte apart 1 (by decide)) _
  exact image_write8 loaded (apartByte apart 0 (by decide)) _


theorem offset_contains (r : Region) (valid : r.Valid) (offset : Nat) (inside : offset < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 offset) := by
  have limit : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  have offsetLimit : offset < 2 ^ 64 := by omega
  have sumLimit : r.base.toNat + offset < 2 ^ 64 := by omega
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetLimit,
    Nat.mod_eq_of_lt sumLimit]
  omega

theorem code_apart_of_loans {code : Word} {buffer : Region}
    (bufferValid : buffer.Valid) (codeValid : (Region.mk code image.length).Valid)
    (apart : buffer.Disjoint ⟨code, image.length⟩)
    (offset width : Nat) (fits : offset + width ≤ buffer.size) :
    CodeApart code (buffer.base + BitVec.ofNat 64 offset) width := by
  intro i hi j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro same
  have inBuffer := offset_contains buffer bufferValid (offset + i) (by omega)
  have inCode := offset_contains ⟨code, image.length⟩ codeValid j hj
  exact apart _ inBuffer (same.symm ▸ inCode)

theorem read64_extract_byte (m : Memory) (p : Word) (k : Nat) (within : k < 8) :
    (m.read64 p).extractLsb' (8*k) 8 = m.read8 (p + BitVec.ofNat 64 k) :=
  read64_byte m p k within

end Quic.RangesAdd.ARM64
