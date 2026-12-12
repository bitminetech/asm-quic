import Proofs.QuicLowSArithmetic
import Expected.QuicLowSBaseline

namespace Quic.LowS

open Quic.Baseline (Address)
open EthLib.Base.ByteOrder

private theorem appendNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = 2^n * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm]

def wordBE (read : Address → BitVec 8) (p : Address) : BitVec 64 :=
  read p ++ read (address p 1) ++ read (address p 2) ++ read (address p 3) ++
    read (address p 4) ++ read (address p 5) ++ read (address p 6) ++ read (address p 7)

def limbsBE (read : Address → BitVec 8) (p : Address) : Limbs :=
  ⟨wordBE read p, wordBE read (address p 8), wordBE read (address p 16), wordBE read (address p 24)⟩

theorem limbSnapshot (read : Address → BitVec 8) (p : Address) :
    (limbsBE read p).value = ofBE (snapshot read p).toList := by
  let octet := fun i => read (address p i)
  have bytes : (snapshot read p).toList = (List.range 32).map (fun i => UInt8.ofBitVec (octet i)) := by
    apply List.ext_getElem
    · simp [snapshot]
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, Vector.getElem_toList]
      simp [snapshot, octet]
  rw [bytes, ofBE_eq_foldl]
  have combine (i j : Nat) : address (address p i) j = address p (i + j) := by
    simp [address, BitVec.ofNat_add, BitVec.add_assoc]
  have rows : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  rw [rows]
  simp only [limbsBE, wordBE, Limbs.value, combine, Nat.reduceAdd, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil, UInt8.toNat_ofBitVec, octet]
  have zero : address p 0 = p := by simp [address]
  rw [zero]
  repeat rw [appendNat]
  omega

end Quic.LowS
