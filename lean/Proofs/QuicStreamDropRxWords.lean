import Proofs.QuicHeapFreeReadFrame

namespace Quic.StreamDropRx

open Quic.HeapAlloc
open Quic.HeapFree (WriteApart applyWrites read_unchanged)

theorem readLE_agree {m m' : Bytes} {base other width : Nat}
    (eq : ∀ i < width, m (base + i) = m' (other + i)) :
    readLE m base width = readLE m' other width := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact eq i hi

theorem readLE_succ (mem : Bytes) (a n : Nat) :
    readLE mem a (n + 1) = (mem a).toNat + 256 * readLE mem (a + 1) n := by
  simp only [readLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have h : (fun (j : Fin n) => mem (a + (j.val + 1))) = (fun j => mem (a + 1 + j.val)) := by
    funext j
    congr 1
    omega
  rw [h]

theorem readLE_bound (m : Bytes) (a n : Nat) : readLE m a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [readLE, EthLib.Base.ByteOrder.ofLE]
  | succ n ih =>
    have byte := UInt8.toNat_lt (m a)
    have hi := ih (a + 1)
    rw [readLE_succ, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256]
    omega

private def digits (x : Nat) : Bytes :=
  fun i => UInt8.ofNat (x / 256 ^ i)

private theorem read_digits (x width : Nat) : readLE (digits x) 0 width = x % 256 ^ width := by
  induction width generalizing x with
  | zero => simp [readLE, EthLib.Base.ByteOrder.ofLE, Nat.mod_one]
  | succ n ih =>
    have shifted : readLE (digits x) (0 + 1) n = readLE (digits (x / 256)) 0 n := by
      apply readLE_agree
      intro i hi
      simp only [digits, Nat.zero_add, Nat.div_div_eq_div_mul]
      rw [Nat.add_comm 1 i, Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]
    rw [readLE_succ, shifted, ih]
    simp only [digits, Nat.pow_zero, Nat.div_one, Nat.pow_succ]
    change x % 256 + 256 * ((x / 256) % 256 ^ n) = _
    rw [Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem read_write_eq (m : Bytes) (w : Write) :
    readLE (w.apply m) w.offset w.width = w.value % 256 ^ w.width := by
  rw [← read_digits]
  apply readLE_agree
  intro i hi
  simp [Write.apply, hi, digits, EthLib.Base.ByteOrder.toLE, Vector.getD,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]

theorem read_after_last (before suffix : List Write) (m : Bytes) (w : Write)
    (apart : ∀ other ∈ suffix, WriteApart other w.offset w.width) :
    readLE (applyWrites (before ++ w :: suffix) m) w.offset w.width = w.value % 256 ^ w.width := by
  simp only [applyWrites, List.foldl_append, List.foldl_cons]
  change readLE (applyWrites suffix (w.apply (applyWrites before m))) w.offset w.width = _
  rw [read_unchanged _ _ _ _ apart, read_write_eq]

end Quic.StreamDropRx
