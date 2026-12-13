import Proofs.QuicRecvPNRISCV64Sites
import Proofs.QuicRecvPNMemoryReference

noncomputable section
namespace Quic.RecvPN.RISCV64

open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def bytesAt (g : Guest) (s : RAMMachine) : ByteMemory :=
  fun a => UInt8.ofBitVec (liveByte g s (BitVec.ofNat 64 a))

theorem bytesOfPut (g : Guest) (s : RAMMachine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r) :
    bytesAt g (put s r v) = bytesAt g s := rfl

theorem wordOfPut (g : Guest) (s : RAMMachine) (r : LeanRV64D.Register) (v : LeanRV64D.RegisterType r)
    (a : Address) : liveWord g (put s r v) a = liveWord g s a := rfl

theorem patchByteInside {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) {a : Address} (write : MayWrite g a) (word : Address) {i : Nat} (lane : i < 8) :
    liveByte g (patchWord s (g.physicalAt a) word) (addr a i) = (word >>> (8 * i)).setWidth 8 := by
  unfold liveByte
  rw [loaded.physicalWrite a write i lane]
  exact congrArg (·.getD 0) (patchWord_byte s (g.physicalAt a) word i lane)

theorem patchByteOutside {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) {a x : Address} (write : MayWrite g a) (word : Address)
    (outside : ∀ i < 8, x ≠ addr a i) :
    liveByte g (patchWord s (g.physicalAt a) word) x = liveByte g s x := by
  unfold liveByte
  rw [patchWord_outside]
  intro i lane eq
  exact outside i lane (loaded.writableNoSynonym a write x i lane (BitVec.eq_of_toNat_eq eq))

theorem mappedToNat (m : LinuxMapping) (a : Address) (n : Nat) :
    (mappedBytes m a n).toNat =
      ((List.range n).map (fun i => (m.byteAt (addr a i)).toNat * 256 ^ i)).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [mappedBytes, addr]
    | succ n =>
      rw [List.range_succ_eq_map]
      simp only [mappedBytes, BitVec.toNat_append, List.map_cons, List.map_map,
        Function.comp_apply, List.sum_cons, Nat.pow_zero, Nat.mul_one]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (m.byteAt a).isLt, Nat.shiftLeft_eq, ih]
      rw [Nat.add_comm]
      congr 1
      · simp [addr]
      change _ * 256 = _
      have distributive (xs : List Nat) :
          ((xs.map (fun i => (m.byteAt (addr (a+1) i)).toNat * 256 ^ i)).sum)*256 =
          (xs.map (fun i => (m.byteAt (addr a (i+1))).toNat * 256 ^ (i + 1))).sum := by
        induction xs with
        | nil => simp
        | cons i rest step =>
          simp only [List.map_cons, List.sum_cons, Nat.add_mul, step, Nat.pow_succ, ← Nat.mul_assoc]
          have address : addr (a+1) i = addr a (i+1) := by
            simp [addr, BitVec.ofNat_add]
            bv_omega
          rw [address]
      exact distributive (List.range (n+1))

theorem wordReadBytes (g : Guest) (s : RAMMachine) (a : Address) (fits : a.toNat+8 ≤ 2^64) :
    (liveWord g s a).toNat = readWord (bytesAt g s) a.toNat := by
  unfold liveWord readWord
  rw [mappedToNat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i h
  have i_lt := List.mem_range.mp h
  unfold bytesAt liveMapping
  change (liveByte g s (addr a i)).toNat * 256 ^ i =
    (UInt8.ofBitVec (liveByte g s (BitVec.ofNat 64 (a.toNat + i)))).toNat * 256 ^ i
  rw [← addrNat a i (by omega), BitVec.ofNat_toNat]
  rfl

theorem patchBytes {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) {a : Address} (write : MayWrite g a) (bound : a.toNat + 8 ≤ 2^64) (word : Address)
    (x : Nat) (xBound : x < 2^64) :
    bytesAt g (patchWord s (g.physicalAt a) word) x =
      wordStore (bytesAt g s) a.toNat word.toNat x := by
  unfold wordStore
  split
  · rename_i inside
    let i := x-a.toNat
    have idx : i < 8 := by dsimp [i]; omega
    have atByte : BitVec.ofNat 64 x = addr a i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt xBound, addrNat _ _ (by omega)]
      dsimp [i]
      omega
    unfold bytesAt
    rw [atByte, patchByteInside loaded _ write _ idx]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, byteOf, UInt8.toNat_ofNat]
    rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by exact (Nat.pow_mul 2 8 i).symm]
    rfl
  · rename_i outside
    unfold bytesAt
    rw [patchByteOutside loaded _ write]
    intro i idx eq
    have eqN := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt xBound, addrNat _ _ (by omega)] at eqN
    exact outside (by omega)

private theorem wordStitch (m : LinuxMapping) (a : Address) :
    mappedBytes m a 8 =
      m.byteAt (addr a 7) ++ m.byteAt (addr a 6) ++ m.byteAt (addr a 5) ++ m.byteAt (addr a 4) ++
      m.byteAt (addr a 3) ++ m.byteAt (addr a 2) ++ m.byteAt (addr a 1) ++ m.byteAt (addr a 0) := by
  simp only [mappedBytes, addr, BitVec.add_assoc, BitVec.add_zero,
    show 1#64 + 1#64 = 2#64 by decide,
    show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide,
    show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide,
    show 1#64 + 6#64 = 7#64 by decide,
    show 2#64 + 1#64 = 3#64 by decide,
    show 2#64 + 2#64 = 4#64 by decide,
    show 2#64 + 3#64 = 5#64 by decide,
    show 2#64 + 4#64 = 6#64 by decide,
    show 2#64 + 5#64 = 7#64 by decide,
    show 3#64 + 1#64 = 4#64 by decide,
    show 3#64 + 2#64 = 5#64 by decide,
    show 3#64 + 3#64 = 6#64 by decide,
    show 3#64 + 4#64 = 7#64 by decide,
    show 4#64 + 1#64 = 5#64 by decide,
    show 4#64 + 2#64 = 6#64 by decide,
    show 4#64 + 3#64 = 7#64 by decide,
    show 5#64 + 1#64 = 6#64 by decide,
    show 5#64 + 2#64 = 7#64 by decide,
    show 6#64 + 1#64 = 7#64 by decide]

theorem patchWordOn {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) {a : Address} (write : MayWrite g a) (word : Address) :
    liveWord g (patchWord s (g.physicalAt a) word) a = word := by
  simp only [liveWord, wordStitch, liveMapping]
  rw [patchByteInside loaded s write word (by decide : 7 < 8),
    patchByteInside loaded s write word (by decide : 6 < 8),
    patchByteInside loaded s write word (by decide : 5 < 8),
    patchByteInside loaded s write word (by decide : 4 < 8),
    patchByteInside loaded s write word (by decide : 3 < 8),
    patchByteInside loaded s write word (by decide : 2 < 8),
    patchByteInside loaded s write word (by decide : 1 < 8),
    patchByteInside loaded s write word (by decide : 0 < 8)]
  simp only [Nat.reduceMul, BitVec.setWidth_ushiftRight_eq_extractLsb]
  bv_decide

theorem patchWordOff {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) {a b : Address} (write : MayWrite g a) (word : Address)
    (apart : ∀ i < 8, ∀ j < 8, addr b i ≠ addr a j) :
    liveWord g (patchWord s (g.physicalAt a) word) b = liveWord g s b := by
  simp only [liveWord, wordStitch, liveMapping]
  rw [patchByteOutside loaded s write word (apart 7 (by decide)),
    patchByteOutside loaded s write word (apart 6 (by decide)),
    patchByteOutside loaded s write word (apart 5 (by decide)),
    patchByteOutside loaded s write word (apart 4 (by decide)),
    patchByteOutside loaded s write word (apart 3 (by decide)),
    patchByteOutside loaded s write word (apart 2 (by decide)),
    patchByteOutside loaded s write word (apart 1 (by decide)),
    patchByteOutside loaded s write word (apart 0 (by decide))]

theorem liveWordCongr (g : Guest) (s t : RAMMachine) (a : Address)
    (same : ∀ i < 8, liveByte g s (addr a i) = liveByte g t (addr a i)) :
    liveWord g s a = liveWord g t a := by
  simp only [liveWord, wordStitch, liveMapping]
  rw [same 7 (by decide), same 6 (by decide), same 5 (by decide), same 4 (by decide),
    same 3 (by decide), same 2 (by decide), same 1 (by decide), same 0 (by decide)]

end Quic.RecvPN.RISCV64
