import Proofs.QuicOnCRState

namespace Quic.OnCR
open EthLib.Networking.Quic.Tls Wire
open EthLib.Networking.Encoding
open Quic.SigalgsOk (uint16 uint16_bound readPoint readUint16)

theorem readSize (hi lo : UInt8) (xs : List UInt8) :
    blob 2 0 65535 (hi :: lo :: xs) =
    if uint16 hi lo ≤ xs.length then
      .ok (xs.take (uint16 hi lo), xs.drop (uint16 hi lo))
    else .error (.truncated (uint16 hi lo) xs.length) := by
  have h : uint16 hi lo ≤ 65535 := Nat.le_of_lt_succ (uint16_bound hi lo)
  simp [blob, require, ByteReader.require, ByteReader.bytes, StateT.bind, bind,
    readUint16, Except.bind, h, show ∀ a b : Nat, min a b = a ↔ a ≤ b from by intros; omega]

theorem readContext (c : UInt8) (xs : List UInt8) :
    blob 1 0 255 (c :: xs) =
    if c.toNat ≤ xs.length then
      .ok (xs.take c.toNat, xs.drop c.toNat)
    else .error (.truncated c.toNat xs.length) := by
  have h : c.toNat ≤ 255 := Nat.le_of_lt_succ c.toBitVec.isLt
  have hc : Wire.uint 1 (c :: xs) = .ok (c.toNat,xs) := by
    change Except.ok (EthLib.Base.ByteOrder.ofBE [c], xs) = _
    simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]
  simp [blob, require, ByteReader.require, ByteReader.bytes, StateT.bind, bind,
    hc, Except.bind, h, show ∀ a b : Nat, min a b = a ↔ a ≤ b from by intros; omega]

def ext (a b : UInt8) (payload : List UInt8) : Extension :=
  ⟨⟨uint16 a b, uint16_bound a b⟩, payload.toByteArray⟩

theorem readField (a b hi lo : UInt8) (xs : List UInt8) :
    readExtension (a :: b :: hi :: lo :: xs) =
      if uint16 hi lo ≤ xs.length then
        .ok (ext a b (xs.take (uint16 hi lo)), xs.drop (uint16 hi lo))
      else .error (.truncated (uint16 hi lo) xs.length) := by
  by_cases h : uint16 hi lo ≤ xs.length <;>
    simp [h, readExtension, readPoint, readSize, StateT.bind, StateT.pure, bind, pure,
    Except.bind, Except.pure, ext]

def result (t c : Bool) (xs : List Extension) : Except Error (List Extension) → Nat
  | .ok ys => finish (pending t c (xs ++ ys))
  | .error (.duplicateExtension _) => illegal
  | .error _ => malformed

def remaining (t c : Bool) (xs : List Extension) (fuel : Nat) (input : List UInt8) :=
  result t c xs (many readExtension fuel input)

theorem remaining_empty (t c : Bool) (xs : List Extension) (fuel : Nat) :
    remaining t c xs fuel [] = finish (pending t c xs) := by
  simp [remaining, many, result]

theorem remaining_short (t c : Bool) (xs : List Extension) (fuel : Nat)
    (input : List UInt8) (hne : input ≠ []) (h : input.length < 4) :
    remaining t c xs (fuel+1) input = malformed := by
  match input with
  | [] => contradiction
  | [_] => rfl
  | [a,b] =>
    have cut : readExtension [a,b] = .error (.truncated 2 0) := by
      simp only [readExtension, StateT.bind, bind, readPoint, Except.bind]
      rfl
    rw [remaining, many, cut]
    rfl
  | [a,b,d] =>
    have cut : readExtension [a,b,d] = .error (.truncated 2 1) := by
      simp only [readExtension, StateT.bind, bind, readPoint, Except.bind]
      rfl
    rw [remaining, many, cut]
    rfl
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega

theorem remaining_step (t c : Bool) (xs : List Extension) (fuel : Nat)
    (a b hi lo : UInt8) (rest : List UInt8) :
    remaining t c xs (fuel+1) (a :: b :: hi :: lo :: rest) =
    if uint16 hi lo ≤ rest.length then
      remaining t c (xs ++ [ext a b (rest.take (uint16 hi lo))]) fuel
        (rest.drop (uint16 hi lo))
    else malformed := by
  unfold remaining
  rw [many, readField]
  split
  · cases hm : many readExtension fuel (rest.drop (uint16 hi lo)) <;>
      simp [hm, bind, pure, Except.bind, Except.pure, result]
    rename_i err
    cases err <;> rfl
  · rfl

end Quic.OnCR
