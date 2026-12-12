import Proofs.QuicDerSigPutX86_64Execution

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (address address_add contains_address contains_subregion region slice slice_ext)
open Quic.DerIntPut.X86_64 (ByteFrame agreeReadN storeOther)

private theorem wordByte (m : Mem) (p v : Address) (n i : Nat)
    (within : i < n) (size : n ≤ 8) :
    (m.writeN p v n).read (address p i) = (v >>> (8 * i)).setWidth 8 := by
  induction n generalizing m p v i with
  | zero => omega
  | succ n ih =>
    change ((m.write p (v.setWidth 8)).writeN (p+1) (v >>> 8) n).read (address p i) = _
    cases i with
    | zero =>
      have notTail (j : Nat) (hj : j < n) : p ≠ address (p+1) j := by
        intro same
        change p = p + 1#64 + BitVec.ofNat 64 j at same
        bv_omega
      rw [Quic.DerIntPut.address_zero, storeOther _ _ _ _ n notTail, Mem.read_write_same]
      simp
    | succ i =>
      have ptr : address p (i+1) = address (p+1) i := by
        change address p (i+1) = address (address p 1) i
        rw [address_add, Nat.add_comm 1]
      rw [ptr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem readNBits (m : Mem) (p v : Address) (n : Nat)
    (bytes : ∀ i < n, m.read (address p i) = (v >>> (8 * i)).setWidth 8) (i : Nat) :
    (m.readN p n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i) := by
  induction n generalizing p v i with
  | zero => simp [Mem.readN]
  | succ n ih =>
    have first := bytes 0 (by omega)
    simp only [Quic.DerIntPut.address_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at first
    have tail (k : Nat) (hk : k < n) :
        m.read (address (p + 1) k) = ((v >>> 8) >>> (8 * k)).setWidth 8 := by
      change m.read (address (address p 1) k) = _
      rw [address_add, bytes (1+k) (by omega),
        ← BitVec.shiftRight_add]
      congr 2
      omega
    show (((m.readN (p+1) n) <<< 8) ||| (m.read p).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, first,
      BitVec.getLsbD_setWidth]
    by_cases low : i < 8
    · simp [low, show i < 64 by omega, show i < 8 * (n+1) by omega]
    · rw [ih _ _ tail, BitVec.getLsbD_ushiftRight, show 8 + (i-8) = i by omega]
      by_cases wide : i < 64
      · simp [low, wide, show (i-8 < 8*n) ↔ (i < 8*(n+1)) by omega]
      · simp [low, wide, BitVec.getLsbD_of_ge v i (by omega)]

theorem readWordWrite (m : Mem) (p v : Address) :
    (m.writeSize .q p v).readSize .q p = v := by
  change (m.writeN p v 8).readN p 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readNBits _ p v 8 (fun j hj => wordByte m p v 8 j hj (by decide))]
  simp [show i < 8 * 8 by omega]

theorem readWordOther (m : Mem) (p q v : Address)
    (apart : ∀ i < 8, ∀ j < 8, address p i ≠ address q j) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  apply agreeReadN
  intro j hj
  exact storeOther _ _ _ _ 8 (fun i hi => (apart i hi j hj).symm)

theorem wrapperImageFrame {base : Address} {m t : Mem} {allowed : Address → Prop}
    (img : HasImage base m) (frame : ByteFrame allowed m t)
    (outside : ∀ i < imageX86_64.length, ¬ allowed (address base i)) :
    HasImage base t := by
  intro i hi
  rw [frame _ (outside i hi), img _ hi]

theorem integerImageFrame {base : Address} {m t : Mem} {allowed : Address → Prop}
    (img : Quic.DerIntPut.X86_64.HasImage base m) (frame : ByteFrame allowed m t)
    (outside : ∀ i < 95, ¬ allowed (address base i)) :
    Quic.DerIntPut.X86_64.HasImage base t := by
  intro i hi
  rw [frame _ (outside i hi), img _ hi]

end Quic.DerSigPut.X86_64
