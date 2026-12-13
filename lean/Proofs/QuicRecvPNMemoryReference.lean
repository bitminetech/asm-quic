import Proofs.QuicRecvPNReference
import Expected.QuicRangeInsertContract
import Expected.QuicRangeRemoveContract

namespace Quic.RecvPN

def rangeByte (r : Range) (offset : Nat) : UInt8 :=
  if offset < 8 then byteOf r.lo offset else byteOf r.hi (offset - 8)

def countAt (space address : Nat) : Prop :=
  space + 72 ≤ address ∧ address < space + 80

def slotsAt (space n address : Nat) : Prop :=
  slotAddress space 0 ≤ address ∧ address < slotAddress space n

instance (space address : Nat) : Decidable (countAt space address) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

instance (space n address : Nat) : Decidable (slotsAt space n address) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def rangeImage (old : ByteMemory) (space : Nat) (ranges : List Range) (a : Nat) : UInt8 :=
  if countAt space a then byteOf ranges.length (a - (space + 72))
  else
    if hslot : slotsAt space ranges.length a then
      rangeByte (ranges[(a - (space + 80)) / 16]'(by
        simp [slotsAt, slotAddress, rangesOffset] at hslot
        omega)) ((a - (space + 80)) % 16)
    else old a

theorem rangeImageSlot (old : ByteMemory) (space : Nat) (ranges : List Range)
    (j k : Nat) (active : j < ranges.length) (lane : k < 16) :
    rangeImage old space ranges (slotAddress space j + k) = rangeByte ranges[j] k := by
  unfold rangeImage
  have hcount : ¬ countAt space (slotAddress space j + k) := by
    simp [countAt, slotAddress, rangesOffset]; omega
  have hslot : slotsAt space ranges.length (slotAddress space j + k) := by
    simp [slotsAt, slotAddress, rangesOffset]; omega
  simp only [if_neg hcount, dif_pos hslot]
  have sub : slotAddress space j + k - (space + 80) = 16*j + k := by
    simp [slotAddress, rangesOffset]; omega
  simp only [show (slotAddress space j + k - (space + 80))/16 = j by rw [sub]; omega,
    show (slotAddress space j + k - (space + 80))%16 = k by rw [sub]; omega]

theorem rangeImageSpec (old : ByteMemory) (space seen : Nat) (ranges : List Range) (a : Nat) :
    memoryAfter old space seen (.recorded false ranges) a =
      if seen ≤ a ∧ a < seen + 8 then byteOf 0 (a - seen) else rangeImage old space ranges a := by
  by_cases output : seen ≤ a ∧ a < seen + 8
  · simp [memoryAfter, output]
  simp [memoryAfter, output, rangeImage]
  by_cases count : countAt space a
  · have hcount : space + countOffset ≤ a ∧ a < space + countOffset + 8 := count
    rw [if_pos hcount, if_pos count]
    rfl
  · have hcount : ¬ (space + countOffset ≤ a ∧ a < space + countOffset + 8) := by
      simpa [countAt, countOffset] using count
    rw [if_neg hcount, if_neg count]
    by_cases start : space + rangesOffset ≤ a
    · rw [if_pos start]
      by_cases active : (a - (space + 80)) / 16 < ranges.length
      · have hslot : slotsAt space ranges.length a := by
          simp [slotsAt, slotAddress, rangesOffset] at start ⊢
          omega
        rw [dif_pos hslot]
        rw [show rangesOffset = 80 from rfl]
        rw [List.getElem?_eq_getElem active]
        rfl
      · have hslot : ¬ slotsAt space ranges.length a := by
          simp [slotsAt, slotAddress, rangesOffset] at start ⊢
          omega
        rw [dif_neg hslot, show rangesOffset = 80 from rfl,
          List.getElem?_eq_none (Nat.le_of_not_lt active)]
    · have hslot : ¬ slotsAt space ranges.length a := by
        simp [slotsAt, slotAddress, rangesOffset] at start ⊢
        omega
      rw [dif_neg hslot, if_neg start]

theorem encodingExt {old result : ByteMemory} {space : Nat} {ranges : List Range}
    (count : ∀ a, countAt space a → result a = byteOf ranges.length (a - (space + 72)))
    (slots : ∀ (i k : Nat) (hi : i < ranges.length), k < 16 →
      result (slotAddress space i + k) = rangeByte ranges[i] k)
    (other : ∀ a, ¬ countAt space a → ¬ slotsAt space ranges.length a → result a = old a) :
    result = rangeImage old space ranges := by
  funext a
  unfold rangeImage
  split
  · exact count a ‹_›
  split
  · rename_i _ within
    have start : space + 80 ≤ a := by
      exact within.1
    have eq : slotAddress space ((a - (space + 80)) / 16) + (a - (space + 80)) % 16 = a := by
      simp [slotAddress, rangesOffset]
      omega
    simpa only [eq] using slots ((a - (space + 80)) / 16) ((a - (space + 80)) % 16)
      (by simp [slotsAt, slotAddress, rangesOffset] at within; omega) (by omega)
  · exact other a ‹_› ‹_›

/-- Entry bytes for the count and active ranges. -/
def Encodes (mem : ByteMemory) (space : Nat) (ranges : List Range) : Prop :=
  rangeImage mem space ranges = mem

theorem Encodes.count {mem : ByteMemory} {space : Nat} {ranges : List Range}
    (enc : Encodes mem space ranges) {a : Nat} (inside : countAt space a) :
    mem a = byteOf ranges.length (a - (space + 72)) := by
  have ev := congrFun enc a
  rw [rangeImage, if_pos inside] at ev
  exact ev.symm

theorem Encodes.slot {mem : ByteMemory} {space : Nat} {ranges : List Range}
    (enc : Encodes mem space ranges) {j k : Nat} (active : j < ranges.length) (lane : k < 16) :
    mem (slotAddress space j + k) = rangeByte ranges[j] k := by
  rw [← congrFun enc (slotAddress space j + k), rangeImageSlot _ _ _ j k active lane]

def insertRanges (ranges : List Range) (i pn : Nat) : List Range :=
  ((Update.insert i).record pn ranges).take capacity

theorem insertRangesLength (ranges : List Range) (i pn : Nat) (idx : i ≤ ranges.length) :
    (insertRanges ranges i pn).length = min (ranges.length + 1) capacity := by
  simp [insertRanges, Update.record, Nat.min_eq_left idx]
  omega

theorem insertRangesAt (ranges : List Range) (i pn j : Nat) (idx : i ≤ ranges.length)
    (active : j < (insertRanges ranges i pn).length) :
    (insertRanges ranges i pn)[j] =
      if h : j < i then ranges[j]'(by omega)
      else if hsame : j = i then ⟨pn, pn⟩ else ranges[j-1]'(by rw [insertRangesLength _ _ _ idx] at active; omega) := by
  simp only [insertRanges, Update.record, List.getElem_take, List.getElem_append]
  by_cases before : j < i
  · simp [before, Nat.min_eq_left idx]
  · have n : ¬ j < (ranges.take i).length := by simp [Nat.min_eq_left idx, before]
    rw [dif_neg before, dif_neg n]
    simp only [List.length_take, Nat.min_eq_left idx]
    by_cases same : j = i
    · simp [same]
    · have positive : ¬ j-i = 0 := by omega
      simp only [dif_neg same, List.getElem_cons, dif_neg positive, List.getElem_drop]
      first | omega | congr 1
      omega

theorem insertImage (mem : ByteMemory) (space i : Nat) (pn : UInt64)
    (rs : List Range) (enc : Encodes mem space rs)
    (idx : i ≤ rs.length) (legal : rs.length ≤ capacity) :
    Quic.RangeInsert.memoryAfter mem space rs.length i pn =
      rangeImage mem space (insertRanges rs i pn.toNat) := by
  have length := insertRangesLength rs i pn.toNat idx
  have activeLength := Nat.min_le_left (rs.length + 1) capacity
  have bound := Nat.min_le_right (rs.length + 1) capacity
  have valid : Quic.RangeInsert.valid rs.length i := ⟨legal, idx⟩
  have next : Quic.RangeInsert.nextCount rs.length i = (insertRanges rs i pn.toNat).length := by
    simp [Quic.RangeInsert.nextCount, valid, length, capacity, Quic.RangeInsert.capacity]
  have address (j : Nat) : Quic.RangeInsert.slotAddress space j = slotAddress space j := rfl
  have arithmetic (j k : Nat) (lane : k < 16) :
      Quic.RangeInsert.slotAddress space j ≤ slotAddress space j + k ∧
      slotAddress space j + k < Quic.RangeInsert.slotAddress space (j+1) := by
    simp [Quic.RangeInsert.slotAddress, slotAddress, rangesOffset]; omega
  apply encodingExt
  · intro a ha
    have eq : space + Quic.RangeInsert.countOffset ≤ a ∧
        a < space + Quic.RangeInsert.countOffset + 8 := ha
    unfold Quic.RangeInsert.memoryAfter
    by_cases hi : i < Quic.RangeInsert.capacity
    · rw [if_pos ⟨valid, hi⟩, if_pos eq, next]
      rfl
    · rw [if_neg (fun h => hi h.2), enc.count ha, length]
      have hi12 : 12 ≤ i := Nat.le_of_not_gt hi
      have len : rs.length = 12 := by unfold capacity at legal; omega
      simp [len, capacity]
  · intro j k hj hk
    rw [insertRangesAt _ _ _ _ idx hj]
    have count : ¬ (space + Quic.RangeInsert.countOffset ≤ slotAddress space j + k ∧
        slotAddress space j + k < space + Quic.RangeInsert.countOffset + 8) := by
      simp [Quic.RangeInsert.countOffset, slotAddress, rangesOffset]; omega
    unfold Quic.RangeInsert.memoryAfter
    by_cases before : j < i
    · rw [dif_pos before, ← enc.slot (by omega) hk]
      by_cases hi : i < Quic.RangeInsert.capacity
      · rw [if_pos ⟨valid, hi⟩, if_neg count, if_neg, if_neg]
        all_goals simp [Quic.RangeInsert.slotAddress, slotAddress, rangesOffset]; omega
      · rw [if_neg (fun h => hi h.2)]
    · have hi : i < Quic.RangeInsert.capacity := by rw [length] at hj; unfold capacity at hj; unfold Quic.RangeInsert.capacity; omega
      rw [dif_neg before, if_pos ⟨valid, hi⟩, if_neg count]
      by_cases same : j = i
      · subst j
        rw [dif_pos rfl, if_pos (arithmetic _ _ hk)]
        have offset : slotAddress space i + k - Quic.RangeInsert.slotAddress space i = k := by simp [address]
        rw [offset]
        unfold rangeByte byteOf
        by_cases half : k < 8
        · rw [if_pos half, Nat.mod_eq_of_lt half]
        · rw [if_neg half, show k % 8 = k - 8 by omega]
      · rw [dif_neg same, if_neg, if_pos, ← enc.slot (by rw [length] at hj; omega) hk]
        · first | omega | congr 1
          simp [slotAddress, rangesOffset]; omega
        · rw [next]
          simp [Quic.RangeInsert.slotAddress, slotAddress, rangesOffset]
          omega
        · simp [Quic.RangeInsert.slotAddress, slotAddress, rangesOffset]
          omega
  · intro a hc hs
    unfold Quic.RangeInsert.memoryAfter
    by_cases hi : i < Quic.RangeInsert.capacity
    · rw [if_pos ⟨valid, hi⟩, if_neg (show ¬ (space + Quic.RangeInsert.countOffset ≤ a ∧ a < space + Quic.RangeInsert.countOffset + 8) from hc), if_neg, if_neg]
      · intro h
        apply hs
        rw [← next]
        simp [slotsAt, slotAddress, Quic.RangeInsert.slotAddress, rangesOffset] at h ⊢
        omega
      · intro h
        apply hs
        rw [← next]
        have bound : i+1 ≤ Quic.RangeInsert.nextCount rs.length i := by
          rw [next, length]
          unfold capacity
          unfold Quic.RangeInsert.capacity at hi
          omega
        simp [slotsAt, slotAddress, Quic.RangeInsert.slotAddress, rangesOffset] at h ⊢
        omega
    · rw [if_neg (fun h => hi h.2)]

def wordStore (mem : ByteMemory) (address word : Nat) : ByteMemory :=
  fun a => if address ≤ a ∧ a < address + 8 then byteOf word (a-address) else mem a

def modifyRanges (rs : List Range) (index value : Nat) (high : Bool) : List Range :=
  rs.modify index fun r => if high then { r with hi := value } else { r with lo := value }

theorem modifyImage (mem : ByteMemory) (space i value : Nat) (high : Bool)
    (rs : List Range) (enc : Encodes mem space rs) (idx : i < rs.length) :
    wordStore mem (slotAddress space i + (if high then 8 else 0)) value =
      rangeImage mem space (modifyRanges rs i value high) := by
  have length : (modifyRanges rs i value high).length = rs.length := by simp [modifyRanges]
  apply encodingExt
  · intro a ha
    rw [length, ← enc.count ha]
    apply if_neg
    simp [countAt] at ha
    cases high <;> simp [slotAddress, rangesOffset] <;> omega
  · intro j k hj hk
    have active : j < rs.length := length ▸ hj
    have old := enc.slot active hk
    unfold modifyRanges
    rw [List.getElem_modify]
    unfold wordStore
    by_cases same : j = i
    · subst j
      cases high <;> simp only [if_false, if_true, Bool.false_eq_true, rangeByte] at old ⊢
      all_goals
        by_cases half : k < 8
        · simp only [if_pos half] at old ⊢
          split
          · rename_i inside
            first | omega | (congr 1; omega)
          · rename_i outside
            first | exact old | exact False.elim (outside (by omega))
        · simp only [if_neg half] at old ⊢
          split
          · rename_i inside
            first | omega | (congr 1; omega)
          · rename_i outside
            first | exact old | exact False.elim (outside (by omega))
    · rw [if_neg (Ne.symm same), if_neg]
      · exact old
      · cases high <;> simp [slotAddress, rangesOffset] <;> omega
  · intro a _ hs
    apply if_neg
    intro h
    apply hs
    rw [length]
    cases high <;> simp [slotsAt, slotAddress, rangesOffset] at h ⊢ <;> omega

theorem encodesImage (mem : ByteMemory) (space : Nat) (rs : List Range) :
    Encodes (rangeImage mem space rs) space rs := by
  funext a
  unfold rangeImage
  split <;> simp_all

theorem removeImage (mem : ByteMemory) (space i : Nat)
    (rs : List Range) (enc : Encodes mem space rs)
    (idx : i < rs.length) (legal : rs.length ≤ capacity) :
    Quic.RangeRemove.memoryAfter mem space rs.length i =
      rangeImage mem space (rs.eraseIdx i) := by
  have length : (rs.eraseIdx i).length = rs.length - 1 := by simp [List.length_eraseIdx, idx]
  have status : Quic.RangeRemove.status rs.length i = 0 := by
    simp [Quic.RangeRemove.status, Quic.RangeRemove.capacity, show rs.length ≤ 12 from legal, idx]
  have next : Quic.RangeRemove.nextCount rs.length i = (rs.eraseIdx i).length := by
    simp [Quic.RangeRemove.nextCount, status, length]
  have aCount (a : Nat) :
      (space + Quic.RangeRemove.countOffset ≤ a ∧ a < space + Quic.RangeRemove.countOffset + 8) =
        countAt space a := rfl
  apply encodingExt
  · intro a inside
    simp only [Quic.RangeRemove.memoryAfter, status, if_true, aCount, if_pos inside, next]
    rfl
  · intro j k hj hk
    have beforeCount : ¬ countAt space (slotAddress space j + k) := by
      simp [countAt, slotAddress, rangesOffset]; omega
    simp only [Quic.RangeRemove.memoryAfter, status, if_true, aCount, if_neg beforeCount]
    by_cases before : j < i
    · have atOld : j < rs.length := by rw [length] at hj; omega
      have eq : (rs.eraseIdx i)[j] = rs[j] := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hj, List.getElem?_eraseIdx_of_lt before,
          List.getElem?_eq_getElem atOld]
      rw [eq, if_neg, enc.slot atOld hk]
      simp [Quic.RangeRemove.slotAddress, slotAddress, rangesOffset]
      omega
    · have atOld : j+1 < rs.length := by rw [length] at hj; omega
      have eq : (rs.eraseIdx i)[j] = rs[j+1] := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hj, List.getElem?_eraseIdx_of_ge (Nat.le_of_not_lt before),
          List.getElem?_eq_getElem atOld]
      rw [eq, if_pos, show slotAddress space j + k + 16 = slotAddress space (j+1) + k by
        simp [slotAddress, rangesOffset]; omega, enc.slot atOld hk]
      rw [length] at hj
      simp [Quic.RangeRemove.slotAddress, slotAddress, rangesOffset]
      omega
  · intro a hc hs
    simp only [Quic.RangeRemove.memoryAfter, status, if_true, aCount, if_neg hc]
    apply if_neg
    intro h
    apply hs
    rw [length]
    simp [slotsAt, slotAddress, Quic.RangeRemove.slotAddress, rangesOffset] at h ⊢
    omega

theorem bridgeRanges_eq (rs : List Range) (i pn : Nat) (next : i+1 < rs.length) :
    (Update.bridge i).record pn rs = (modifyRanges rs i rs[i+1].lo false).eraseIdx (i+1) := by
  induction rs generalizing i with
  | nil => simp at next
  | cons r rs ih =>
    cases i with
    | zero =>
      cases rs with
      | nil => simp at next
      | cons n rs => simp [Update.record, modifyRanges, List.eraseIdx, List.modify]
    | succ i =>
      have h : i+1 < rs.length := by simp at next; omega
      simpa [Update.record, modifyRanges, List.eraseIdx, List.modify] using
        congrArg (r :: ·) (ih i h)

theorem bridgeImage (mem : ByteMemory) (space i : Nat) (rs : List Range)
    (enc : Encodes mem space rs) (next : i+1 < rs.length) (legal : rs.length ≤ capacity) :
    Quic.RangeRemove.memoryAfter (wordStore mem (slotAddress space i) rs[i+1].lo)
        space rs.length (i+1) =
      rangeImage mem space ((Update.bridge i).record 0 rs) := by
  let updated := modifyRanges rs i rs[i+1].lo false
  have len : updated.length = rs.length := by simp [updated, modifyRanges]
  have rew := modifyImage mem space i rs[i+1].lo false rs enc (show i < rs.length by omega)
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at rew
  rw [rew, bridgeRanges_eq _ _ _ next, ← len]
  rw [removeImage _ _ _ _ (encodesImage _ _ _) (len.symm ▸ next) (len.symm ▸ legal)]
  funext a
  unfold rangeImage
  split
  · rfl
  split
  · rfl
  rename_i hc outside
  have byteEq := congrFun rew a
  simp only [rangeImage, if_neg hc] at byteEq
  rw [← byteEq]
  apply if_neg
  intro h
  apply outside
  have shorter : (updated.eraseIdx (i+1)).length = rs.length - 1 := by
    simp [List.length_eraseIdx, len, next]
  rw [shorter]
  simp [slotsAt, slotAddress, rangesOffset] at h ⊢
  omega

end Quic.RecvPN
