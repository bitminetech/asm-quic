import Proofs.QuicHeapFreeX86Effect
import Proofs.QuicHeapAllocRegion

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapAlloc.X86_64 (writeN_other)

def ptr (p : Buffers) (d : Nat) : Val := p.state + BitVec.ofNat 64 d

theorem ptr_add (p : Buffers) (a b : Nat) : ptr p a + BitVec.ofNat 64 b = ptr p (a+b) :=
  addr_add p.state a b

private theorem readLE_succ (mem : Bytes) (a n : Nat) :
    readLE mem a (n+1) = (mem a).toNat + 256 * readLE mem (a+1) n := by
  simp only [readLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have h : (fun (j : Fin n) => mem (a + (j.val+1))) = (fun j => mem (a+1+j.val)) := by
    funext j
    congr 1
    omega
  rw [h]

theorem readN_le (m : Mem) (a : Val) (n : Nat) (limit : n ≤ 8)
    (valid : a.toNat + n ≤ 2^64) :
    readLE (bytes m) a.toNat n = (m.readN a n).toNat ∧ (m.readN a n).toNat < 256^n := by
  induction n generalizing a with
  | zero => simp [readLE, EthLib.Base.ByteOrder.ofLE, Mem.readN]
  | succ n ih =>
    have byte : (bytes m a.toNat).toNat = (m.read a).toNat := by
      unfold bytes
      rw [if_pos a.isLt, BitVec.ofNat_toNat]
      rfl
    by_cases first : n = 0
    · subst n
      rw [readLE_succ, byte]
      change (m.read a).toNat + 256*0 = ((0#64 <<< (8 : Nat)) ||| (m.read a).setWidth 64).toNat ∧
        ((0#64 <<< (8 : Nat)) ||| (m.read a).setWidth 64).toNat < 256^1
      simp only [Nat.mul_zero, Nat.add_zero, BitVec.zero_shiftLeft, BitVec.zero_or,
        BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), true_and, Nat.pow_one]
      exact (m.read a).isLt
    have next : (a+1#64).toNat = a.toNat+1 := by
      have bound : a.toNat + 1 < 2^64 := by omega
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have tail := ih (a+1#64) (by omega) (by rw [next]; omega)
    have small : (m.read a).toNat < 2^8 := (m.read a).isLt
    have limit' : 256^(n+1) ≤ 2^64 := by
      calc
        256^(n+1) ≤ 256^8 := Nat.pow_le_pow_right (by decide) limit
        _ = 2^64 := by decide
    have sub : (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat < 256^(n+1) := by
      rw [Nat.pow_succ]
      omega
    have form :
        (m.readN a (n+1)).toNat = (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat := by
      change (((m.readN (a+1#64) n) <<< (8 : Nat)) ||| (m.read a).setWidth 64).toNat = _
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
      have fit : (m.readN (a+1#64) n).toNat * 2^8 < 2^64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le sub limit')
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
    constructor
    · rw [readLE_succ, byte, ← next, tail.1, form]
      omega
    · rw [form]
      exact sub

theorem le32 (m : Mem) (a : Val) (valid : a.toNat + 4 ≤ 2^64) :
    readLE (bytes m) a.toNat 4 = (m.readSize .d a).toNat :=
  (readN_le m a 4 (by decide) valid).1

theorem le64 (m : Mem) (a : Val) (valid : a.toNat + 8 ≤ 2^64) :
    readLE (bytes m) a.toNat 8 = (m.readSize .q a).toNat :=
  (readN_le m a 8 (by decide) valid).1

theorem read_dword (m : Mem) (a : Val) (valid : a.toNat + 4 ≤ 2^64) :
    Value.trunc .d (m.readSize .d a) = m.readSize .d a := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, Size.mask, BitVec.toNat_and]
  change (m.readSize .d a).toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (readN_le m a 4 (by decide) valid).2

theorem state32 {m : Mem} {p : Buffers} (l : Leases p image.length 8)
    {d : Nat} (fit : d+4 ≤ p.extent) :
    (m.readSize .d (ptr p d)).toNat = readLE (stateBytes (bytes m) p) d 4 := by
  have valid := l.valid p.stateRegion (by simp)
  have addr : (ptr p d).toNat = p.state.toNat+d := offset_nat valid fit (by decide)
  have room : (ptr p d).toNat + 4 ≤ 2^64 := by
    rw [addr]
    exact Nat.le_trans (by change p.state.toNat+d+4 ≤ p.state.toNat+p.extent; omega) valid
  rw [← le32 _ _ room, addr]
  simp [readLE, stateBytes, Nat.add_assoc]

theorem state64 {m : Mem} {p : Buffers} (l : Leases p image.length 8)
    {d : Nat} (fit : d+8 ≤ p.extent) :
    (m.readSize .q (ptr p d)).toNat = readLE (stateBytes (bytes m) p) d 8 := by
  have valid := l.valid p.stateRegion (by simp)
  have addr : (ptr p d).toNat = p.state.toNat+d := offset_nat valid fit (by decide)
  have room : (ptr p d).toNat + 8 ≤ 2^64 := by
    rw [addr]
    exact Nat.le_trans (by change p.state.toNat+d+8 ≤ p.state.toNat+p.extent; omega) valid
  rw [← le64 _ _ room, addr]
  simp [readLE, stateBytes, Nat.add_assoc]

end Quic.HeapFree.X86_64
