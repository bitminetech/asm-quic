import Proofs.QuicTPReadFill
import Proofs.QuicTPReadScope

namespace Quic.TPRead.Registered

/-- The reader has three copies of the bounded decoder. -/
inductive ReadKind where
  | tag
  | size
  | integer
  deriving DecidableEq

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m : Bytes} {cur last : Address} {wire : Wire}
    {i n : Nat}

/-- Each round consumes one byte from the segment and places it at the
    same offset in the slot. The log does not include the byte's value. -/
def copyLog (step : Nat → List Event) (start : Nat) : Nat → List Event
  | 0 => []
  | n+1 => step start ++ copyLog step (start+1) n

theorem copyLog_length (step : Nat → List Event) {k : Nat} (len : ∀ j, (step j).length = k)
    (i n : Nat) : (copyLog step i n).length = n * k := by
  induction n generalizing i with
  | zero => simp [copyLog]
  | succ n ih => rw [copyLog,List.length_append,len,ih,Nat.succ_mul,Nat.add_comm]

theorem Geometry.byteAccess (g : Geometry p b) (hi : i < (window wire).length) :
    writes p b (relativeAddress (b.slot p) i) 1 := by
  rw [copy_size] at hi
  exact .inr (g.slot_part (by omega) (by omega)).1

theorem Segment.byteAccess (h : Segment b m cur last wire) (hi : i < (window wire).length) :
    reads p b (relativeAddress cur i) 1 :=
  .inr (.inl (h.address hi).1)

theorem nextIndex (hi : i < (window wire).length) :
    let n := (window wire).length
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) ∧
    ((BitVec.ofNat 64 i + 1).toNat < (BitVec.ofNat 64 n).toNat ↔ i+1 < n) := by
  rw [copy_size] at hi ⊢
  have step : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  dsimp only
  rw [step,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show min wire.length 8 < 2^64 by omega)]
  exact ⟨rfl,Iff.rfl⟩

end Quic.TPRead.Registered
