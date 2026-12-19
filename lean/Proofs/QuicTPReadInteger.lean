import Proofs.QuicTPReadIteration

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open EthLib.Networking.Quic (Varint)

variable {b : Buffers} {m : Bytes} {cur last : Address} {v xs : Wire} {key : Nat} {num : Varint}

structure IntegerID (key : Nat) : Prop where
  known : key ≤ 16
  scalar : key ∉ [0,2,12,13,15,16]

theorem IntegerID.cases (h : IntegerID key) :
    key = 1 ∨ key = 3 ∨ key = 4 ∨ key = 5 ∨ key = 6 ∨ key = 7 ∨
    key = 8 ∨ key = 9 ∨ key = 10 ∨ key = 11 ∨ key = 14 := by
  obtain ⟨known,scalar⟩ := h
  simp at scalar
  omega

def integerValue (v : Wire) : Option Varint := do
  let (n,[]) ← (Varint.decodeList v).toOption | none
  return n

theorem integerAccept (h : IntegerID key) (c : Context) (q : Pending) (fresh : key ∉ q.seen) :
    accept c q key v = (do
      let n ← integerValue v
      let limits ← integer q.limits key n.val
      return {q with limits,seen := key :: q.seen}) := by
  have no := Nat.not_lt.mpr h.known
  have scalar := h.scalar
  simp at scalar
  simp only [accept,if_neg no]
  simp [fresh,guard,scalar,integerValue]
  cases (Varint.decodeList v).toOption with
  | none => rfl
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    cases rest <;> rfl

theorem Segment.exactWidth (seg : Segment b m cur last v)
    (ok : (Varint.decodeList v).toOption = some (num,xs)) :
    cur + BitVec.ofNat 64 (width v) = last ↔ xs = [] := by
  obtain ⟨_,hi,tail⟩ := decoded_rest ok
  rw [copy_size] at hi
  have := seg.size
  have pos : (cur + BitVec.ofNat 64 (width v)).toNat = cur.toNat + width v :=
    Quic.Copy.address_toNat _ _ (by omega)
  rw [← BitVec.toNat_inj,pos,
    ← List.length_eq_zero_iff,← tail,List.length_drop]
  omega

theorem integerDecoded (ok : (Varint.decodeList v).toOption = some (num,xs)) :
    integerValue v = if xs = [] then some num else none := by
  rw [integerValue,ok]
  cases xs <;> rfl

end Quic.TPRead.Registered
