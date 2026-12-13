import Proofs.QuicRecvPNX86Decision
import Proofs.QuicRecvPNMemoryReference

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def memoryBytes (m : Mem) : ByteMemory := fun a => UInt8.ofBitVec (m.read (BitVec.ofNat 64 a))

theorem readNBounds (m : Mem) (p : Address) (n : Nat) :
    (m.readN p n).toNat < 256^n := by
  induction n generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Mem.readN, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have b := (m.read p).isLt
    have bSmall : (m.read p).toNat < 2^64 := by omega
    rw [Nat.mod_eq_of_lt bSmall]
    have sh := Nat.mod_le ((m.readN (p + 1#64) n).toNat <<< 8) (2^64)
    have low : (((m.readN (p + 1#64) n).toNat <<< 8) % 2^64) % 256 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^64), Nat.shiftLeft_eq]
      exact Nat.mul_mod_left _ _
    have ord := ih (p+1#64)
    rw [Nat.shiftLeft_eq] at sh
    have noWrap : (m.read p).toNat < 256 := b
    have sum (a c : Nat) (ac : a % 256 = 0) (cin : c < 256) : a ||| c = a+c := by
      have equal : a = 2^8 * (a/256) := by omega
      exact (congrArg (· ||| c) equal).trans
        ((Nat.two_pow_add_eq_or_of_lt (i := 8) cin (a/256)).symm.trans (congrArg (· + c) equal.symm))
    change ((((m.readN (p + 1#64) n).toNat <<< 8) % 2^64) ||| (m.read p).toNat) < 256^(n+1)
    rw [sum _ _ low noWrap, Nat.shiftLeft_eq, Nat.pow_succ]
    omega

theorem readNRec (m : Mem) (p : Address) (n : Nat) (small : n < 8) :
    (m.readN p (n+1)).toNat = (m.readN (addr p 1) n).toNat * 256 + (m.read p).toNat := by
  rw [Mem.readN, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have bound := readNBounds m (addr p 1) n
  have mbyte := (m.read p).isLt
  have mHi : (m.read p).toNat < 2^64 := by omega
  have f : 256^n ≤ 256^7 := Nat.pow_le_pow_right (by decide) (by omega)
  have noWrap : (m.readN (addr p 1) n).toNat <<< 8 < 2^64 := by
    rw [Nat.shiftLeft_eq]
    omega
  change (((m.readN (addr p 1) n).toNat <<< 8) % 2^64) ||| (m.read p).toNat % 2^64 = _
  rw [Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt mHi, ← Nat.shiftLeft_add_eq_or_of_lt mbyte, Nat.shiftLeft_eq]

private theorem sumMul (xs : List Nat) (v : Nat) :
    xs.sum * v = (xs.map (· * v)).sum := by
  induction xs with
  | nil => simp
  | cons n xs ih => simp [Nat.add_mul, ih]

theorem readNBytes (m : Mem) (a n : Nat) (limit : n ≤ 8) :
    (m.readN (BitVec.ofNat 64 a) n).toNat =
      ((List.range n).map (fun j => (memoryBytes m (a+j)).toNat * 256^j)).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readNRec _ _ _ (by omega)]
    have eq : addr (BitVec.ofNat 64 a) 1 = BitVec.ofNat 64 (a+1) := by
      unfold addr
      rw [BitVec.ofNat_add]
    rw [eq, ih (a+1) (by omega), List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    simp only [Nat.add_zero, memoryBytes, UInt8.toNat_ofBitVec, Nat.pow_zero, Nat.mul_one]
    rw [Nat.add_comm (m.read (BitVec.ofNat 64 a)).toNat]
    congr 1
    rw [sumMul]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply, Nat.pow_succ]
    rw [show a+1+j = a+(j+1) by omega, Nat.mul_assoc]

theorem readBytes (m : Mem) (a : Nat) :
    (m.readSize .q (BitVec.ofNat 64 a)).toNat = readWord (memoryBytes m) a :=
  readNBytes m a 8 (by decide)

theorem wordOfNatCurrent (w : Word) : BitVec.ofNat 64 w.toNat = w := by simp

theorem actionCount {os : OS} {l : Load os.profile} {g : Guest} (_loaded : Loaded os l g) :
    readWord (entryBytes g) (g.layout.space.base.toNat + 72) = (machineCount g).toNat := by
  have eq : BitVec.ofNat 64 (g.layout.space.base.toNat + 72) = g.layout.space.base + 72 := by
    rw [BitVec.ofNat_add, wordOfNatCurrent]
    rfl
  change readWord (memoryBytes g.machine.mem) (g.layout.space.base.toNat + 72) = _
  rw [← readBytes, eq]
  rfl

theorem actionPacket (g : Guest) :
    readWord (entryBytes g) g.layout.packet.base.toNat = (machinePacket g).toNat := by
  change readWord (memoryBytes g.machine.mem) g.layout.packet.base.toNat = _
  rw [← readBytes, wordOfNatCurrent]
  rfl

def machineRanges (g : Guest) : List Range :=
  decode (entryBytes g) g.layout.space.base.toNat (machineCount g).toNat

theorem rangesLength (g : Guest) : (machineRanges g).length = (machineCount g).toNat := by
  simp [machineRanges, decode]

theorem slotAddressBits (g : Guest) (i h : Nat) :
    BitVec.ofNat 64 (slotAddress g.layout.space.base.toNat i + h) = addr (slot g i) h := by
  simp [slotAddress, rangesOffset, slot, addr, BitVec.ofNat_add]

theorem rangeWordsAt (g : Guest) {i : Nat} (hi : i < (machineRanges g).length) :
    (machineRanges g)[i].lo = (lowerWord g i).toNat ∧ (machineRanges g)[i].hi = (upperWord g i).toNat := by
  have pair : (machineRanges g)[i] = decodeRange (entryBytes g) g.layout.space.base.toNat i := by
    simp only [machineRanges, decode, List.getElem_map, List.getElem_range]
  rw [pair]
  constructor
  · change readWord (memoryBytes g.machine.mem) (slotAddress g.layout.space.base.toNat i) = _
    rw [← readBytes, ← Nat.add_zero (slotAddress g.layout.space.base.toNat i), slotAddressBits, zeroAddress]
    rfl
  · change readWord (memoryBytes g.machine.mem) (slotAddress g.layout.space.base.toNat i + 8) = _
    rw [← readBytes, slotAddressBits]
    rfl

theorem packetBelow {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    (machinePacket g).toNat < pnLimit := by
  have h := loaded.valid.1
  rwa [actionPacket] at h

theorem canonicalRanges {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) : Canonical (machineRanges g) := by
  have h := loaded.valid.2
  rw [show countOffset = 72 from rfl, actionCount loaded] at h
  exact h legal

end Quic.RecvPN.X86_64
