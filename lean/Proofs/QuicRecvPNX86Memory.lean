import Proofs.QuicRecvPNX86SourceBytes

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem memoryByteAt (m : Mem) (a : Address) : memoryBytes m a.toNat = UInt8.ofBitVec (m.read a) := by
  simp [memoryBytes]

theorem byteValue (v : Word) (k : Nat) :
    UInt8.ofBitVec (v.extractLsb' (8*k) 8) = byteOf v.toNat k := by
  change UInt8.ofBitVec _ = UInt8.ofBitVec (BitVec.ofNat 8 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem writeMemoryBytes (m : Mem) (p : Address) (v : Word) (fit : p.toNat + 8 ≤ 2^64)
    (a : Nat) (bound : a < 2^64) :
    memoryBytes (m.writeSize .q p v) a =
      if p.toNat ≤ a ∧ a < p.toNat+8 then byteOf v.toNat (a-p.toNat) else memoryBytes m a := by
  by_cases inside : p.toNat ≤ a ∧ a < p.toNat+8
  · rw [if_pos inside]
    have n : a-p.toNat < 8 := by omega
    have eq : BitVec.ofNat 64 a = addr p (a-p.toNat) := by
      unfold addr
      rw [← show BitVec.ofNat 64 (p.toNat+(a-p.toNat)) = p + BitVec.ofNat 64 (a-p.toNat) by simp [BitVec.ofNat_add],
        show p.toNat + (a-p.toNat) = a by omega]
    unfold memoryBytes
    rw [eq, writeWordByte _ _ _ _ n, byteValue]
  · rw [if_neg inside]
    unfold memoryBytes
    congr 1
    apply writeNOutside
    intro j hj same
    change j < 8 at hj
    have nat := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, addrValue _ _ (by omega)] at nat
    exact inside ⟨by omega, by omega⟩

theorem spaceFitsAddress {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {a : Nat} (inside : g.layout.space.base.toNat ≤ a ∧ a < g.layout.space.base.toNat + spaceSize) :
    ¬ (⟨frame g.machine, 96⟩ : Region).Contains (BitVec.ofNat 64 a) := by
  have valid := spaceRegionValid loaded
  change g.layout.space.base.toNat + spaceSize ≤ 2^64 at valid
  intro stack
  apply spaceStack loaded _ _ stack
  change g.layout.space.base.toNat ≤ (BitVec.ofNat 64 a).toNat ∧
    (BitVec.ofNat 64 a).toNat < g.layout.space.base.toNat + spaceSize
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact inside

theorem spaceSlotValue {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i h : Nat} (inside : i < 12) (half : h ≤ 8) :
    (addr (slot g i) h).toNat = slotAddress g.layout.space.base.toNat i + h := by
  have fits := slotFits loaded inside half
  have lim := spaceRegionValid loaded
  have size : (addr (slot g i) h).toNat + 8 ≤ 2^64 := Nat.le_trans fits.2 lim
  have limit : g.layout.space.base.toNat + spaceSize ≤ 2^64 := lim
  have bound : slotAddress g.layout.space.base.toNat i + h < 2^64 := by
    simp [slotAddress, rangesOffset, spaceSize] at *
    omega
  rw [← slotAddressBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem frameByte {g : Guest} {m : Mem} (mem : FrameOnly g.machine m) (a : Nat)
    (apart : ¬ (⟨frame g.machine, 96⟩ : Region).Contains (BitVec.ofNat 64 a)) :
    memoryBytes m a = entryBytes g a :=
  congrArg UInt8.ofBitVec (mem _ apart)

theorem memoryEncoding (g : Guest) : Encodes (entryBytes g) g.layout.space.base.toNat (machineRanges g) := by
  apply Eq.symm
  apply encodingExt
  · intro a h
    let k := a-(g.layout.space.base.toNat+72)
    have ha : g.layout.space.base.toNat+72+k = a := by
      have first := h.1
      change g.layout.space.base.toNat+72 ≤ a at first
      omega
    have hk : k < 8 := by
      have last := h.2
      change a < g.layout.space.base.toNat+80 at last
      dsimp [k]
      omega
    have address : BitVec.ofNat 64 (g.layout.space.base.toNat+72+k) = addr (g.layout.space.base + 72) k := by
      simp [addr, BitVec.ofNat_add]
    change UInt8.ofBitVec (g.machine.mem.read (BitVec.ofNat 64 a)) = byteOf _ k
    rw [← ha, address, ← readWordByte _ _ _ hk, byteValue, rangesLength]
    rfl
  · intro i k hi hk
    have h := rangeWordsAt g hi
    unfold rangeByte
    by_cases low : k < 8
    · rw [if_pos low, h.1]
      change UInt8.ofBitVec (g.machine.mem.read _) = _
      rw [slotAddressBits, ← readWordByte _ _ _ low, byteValue]
      rfl
    · rw [if_neg low, h.2]
      change UInt8.ofBitVec (g.machine.mem.read _) = _
      have lane : addr (slot g i) k = addr (addr (slot g i) 8) (k-8) := by
        rw [address_add, show 8 + (k-8) = k by omega]
      rw [slotAddressBits, lane, ← readWordByte _ _ _ (by omega), byteValue]
      rfl
  · intro _ _ _; rfl

end Quic.RecvPN.X86_64
