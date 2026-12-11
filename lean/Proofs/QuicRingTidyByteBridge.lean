import Expected.QuicRingTidyByteBridge
import Proofs.QuicRingTidyReference

namespace Quic.RingTidy

set_option maxHeartbeats 4000000

private theorem wordBytes_toNat (m : ByteMemory) (a : Nat) :
    (wordBytes (fun i => (m (a + i)).toBitVec)).toNat = loadWord m a := by
  change (wordBytes (fun i => (m (a + i)).toBitVec)).toNat =
    (m (a + 0)).toNat + 256 * ((m (a + 1)).toNat + 256 * ((m (a + 2)).toNat + 256 *
      ((m (a + 3)).toNat + 256 * ((m (a + 4)).toNat + 256 * ((m (a + 5)).toNat + 256 *
        ((m (a + 6)).toNat + 256 * (m (a + 7)).toNat))))))
  have pack (high : Nat) (low : UInt8) :
      (high <<< 8) ||| low.toNat = high * 256 + low.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show low.toNat < 2 ^ 8 by exact low.toNat_lt),
      Nat.shiftLeft_eq]
  simp only [wordBytes, BitVec.toNat_append, UInt8.toNat_toBitVec, pack]
  omega

theorem projected_word (read : MachineBytes) (a : Nat) : projectedWords read a := by
  intro fit
  have addAddress (i : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 i = BitVec.ofNat 64 (a + i) := by
    exact (BitVec.ofNat_add a i).symm
  have bytes : (fun i => read (BitVec.ofNat 64 a + BitVec.ofNat 64 i)) =
      (fun i => (extractBytes read (a + i)).toBitVec) := by
    funext i
    simp only [addAddress, extractBytes, UInt8.toBitVec_ofBitVec]
  unfold machineWord
  rw [bytes]
  exact wordBytes_toNat (extractBytes read) a

theorem projected_store (read : MachineBytes) (address : Nat) (value : Address) :
    projectedStore read address value := by
  intro fit a valid
  have addressLt : address < 2 ^ 64 := by omega
  have offset :
      (BitVec.ofNat 64 a - BitVec.ofNat 64 address).toNat =
      if address ≤ a then a - address else 2^64 - address + a := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt valid, Nat.mod_eq_of_lt addressLt]
    by_cases after : address ≤ a
    · rw [if_pos after, show 2^64 - address + a = 2^64 + (a - address) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg after, Nat.mod_eq_of_lt (by omega)]
  unfold extractBytes machineStore storeWord
  rw [offset]
  by_cases after : address ≤ a
  · rw [if_pos after]
    by_cases inside : a < address + 8
    · rw [if_pos (show a - address < 8 by omega), dif_pos ⟨after, inside⟩]
      simp only [EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth,
        BitVec.toNat_ushiftRight]
      rfl
    · rw [if_neg (show ¬ a - address < 8 by omega), dif_neg (fun h => inside h.2)]
  · rw [if_neg after, if_neg (show ¬ 2^64 - address + a < 8 by omega),
      dif_neg (fun h => after h.1)]

theorem machineWord_bit24 (read : MachineBytes) (a : Address) :
    (machineWord read a).getLsbD 24 = (read (a + 3)).getLsbD 0 := by
  simp only [machineWord, wordBytes, BitVec.getLsbD_append, BitVec.add_zero]
  rfl

theorem machine_live (read : MachineBytes) (records : Address) (i : Nat) :
    machineLive read records i = liveAt (extractBytes read) records.toNat i := by
  unfold machineLive liveAt recordSize infoOffset
  rw [machineWord_bit24]
  have slot : BitVec.ofNat 64 i <<< 7 = BitVec.ofNat 64 (128 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
    rfl
  have address : records + BitVec.ofNat 64 (128 * i) + 16 + 3 =
      BitVec.ofNat 64 (records.toNat + 128 * i + 16 + 3) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  rw [slot, address]
  simp only [extractBytes, UInt8.toNat_ofBitVec, BitVec.getLsbD]

theorem portable_bridge : PortableBridgeExpected := by
  intro read metadata records metaExtent recordExtent bytes layout a valid
  have fit := layout.metadataFits
  have enough := layout.metadataRoom
  have wordAt (off : Nat) (bound : off ≤ 16) :
      (machineWord read (metadata + BitVec.ofNat 64 off)).toNat =
        loadWord bytes (metadata.toNat + off) := by
    have bitAddr : metadata + BitVec.ofNat 64 off = BitVec.ofNat 64 (metadata.toNat + off) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [bitAddr]
    exact projected_word read _ (by omega)
  have c := wordAt 0 (by decide)
  have h : (machineWord read (metadata + 8)).toNat = loadWord bytes (metadata.toNat + 8) :=
    wordAt 8 (by decide)
  have n : (machineWord read (metadata + 16)).toNat = loadWord bytes (metadata.toNat + 16) :=
    wordAt 16 (by decide)
  simp only [BitVec.add_zero, Nat.add_zero] at c
  have live : machineLive read records = liveAt bytes records.toNat :=
    funext (machine_live read records)
  unfold machineAfter memoryAfter
  simp only [c, h, n, live]
  let head := nextHead (liveAt bytes records.toNat) (loadWord bytes metadata.toNat)
    (loadWord bytes (metadata.toNat + 8)) (loadWord bytes (metadata.toNat + 16))
  let count := nextCount (liveAt bytes records.toNat) (loadWord bytes metadata.toNat)
    (loadWord bytes (metadata.toNat + 8)) (loadWord bytes (metadata.toNat + 16))
  obtain ⟨headRef, countRef, headInside, countInside, _, _, _⟩ :=
    scan_matches_reference (liveAt bytes records.toNat) (loadWord bytes metadata.toNat)
      (loadWord bytes (metadata.toNat + 8)) (loadWord bytes (metadata.toNat + 16)) layout.headBound
  have headFit : head < 2^64 := by
    rw [headRef] at headInside
    have upper := layout.capacityBound
    change head < loadWord bytes metadata.toNat at headInside
    unfold maximumCapacity at upper
    omega
  have countFit : count < 2^64 := by
    rw [countRef] at countInside
    have upper := layout.capacityBound
    have bounded := layout.countBound
    change count ≤ loadWord bytes (metadata.toNat + 16) at countInside
    unfold maximumCapacity at upper
    omega
  have a8 : metadata + 8 = BitVec.ofNat 64 (metadata.toNat + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have a16 : metadata + 16 = BitVec.ofNat 64 (metadata.toNat + 16) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  change extractBytes (machineStore (machineStore read (metadata + 8) (BitVec.ofNat 64 head))
      (metadata + 16) (BitVec.ofNat 64 count)) a =
    storeWord (storeWord bytes (metadata.toNat + 8) head) (metadata.toNat + 16) count a
  rw [a8, a16, projected_store _ _ _ (by omega) a valid,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFit]
  unfold storeWord
  split
  · rfl
  · rw [projected_store _ _ _ (by omega) a valid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt headFit]
    rfl

theorem machineStore_agrees (read updated : MachineBytes) (address value : Address)
    (written : ∀ i, i < 8 → updated (address + BitVec.ofNat 64 i) = (value >>> (8*i)).setWidth 8)
    (framed : ∀ a, (∀ i, i < 8 → a ≠ address + BitVec.ofNat 64 i) → updated a = read a) :
    updated = machineStore read address value := by
  funext a
  unfold machineStore
  split
  · rename_i inside
    have eq : a = address + BitVec.ofNat 64 (a - address).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← written _ inside, ← eq]
  · rename_i outside
    apply framed
    intro i small same
    apply outside
    rw [same, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64)]
    exact small

theorem mask_bit (word : Address) (i : Nat) (valid : i < 64) :
    (word &&& BitVec.twoPow 64 i != 0) = word.getLsbD i := by
  have masked : word &&& BitVec.twoPow 64 i = if word.getLsbD i then BitVec.twoPow 64 i else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    by_cases same : i = j
    · subst j
      cases bit : word.getLsbD i <;>
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_twoPow,
          valid, bit, decide_true, Bool.and_true, Bool.false_eq_true, if_false, if_true]
      change false = (0#64).getLsbD i
      rw [BitVec.getLsbD_zero]
    · simp [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, valid, same, apply_ite (fun v : Address => v.getLsbD j)]
  rw [masked]
  cases bit : word.getLsbD i
  · rfl
  · have nonzero : BitVec.twoPow 64 i ≠ 0 := by
      intro zero
      have bitAt := congrArg (fun x : Address => x.getLsbD i) zero
      simp [valid] at bitAt
    simp only [if_true, bne, beq_eq_false_iff_ne.mpr nonzero, Bool.not_false]

end Quic.RingTidy
