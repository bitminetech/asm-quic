import Proofs.QuicOnCRWire

namespace Quic.OnCR
open EthLib.Networking.Quic.Tls Wire
open EthLib.Networking.Encoding
open Quic.SigalgsOk (uint16)

def block (context : List UInt8) (input : List UInt8) : Nat :=
  match readExtensions 0 input with
  | .error (.duplicateExtension _) => illegal
  | .ok (xs, []) => decision ⟨context.toByteArray,xs⟩
  | _ => malformed

theorem reference_context (c : UInt8) (xs : List UInt8) :
    reference (c :: xs) =
    if c.toNat ≤ xs.length then block (xs.take c.toNat) (xs.drop c.toNat)
    else malformed := by
  have h13 : (13 : UInt8).toNat = 13 := rfl
  by_cases h : c.toNat ≤ xs.length <;>
    simp only [reference, exact, readBody, h13, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure, readContext, h, if_true, if_false]
  cases hp : readExtensions 0 (xs.drop c.toNat) with
  | error err => cases err <;> simp [block, hp]
  | ok val => rcases val with ⟨ys, _|⟨a,as⟩⟩ <;> simp [block, hp, throw, throwThe]

theorem block_empty (context : List UInt8) : block context [] = malformed := rfl

theorem block_short (context : List UInt8) (d : UInt8) :
    block context [d] = malformed := rfl

theorem decision_pending (context : List UInt8) (xs : List Extension)
    (h : uniqueExtensions xs = true) :
    finish (pending false context.isEmpty xs) = decision ⟨context.toByteArray,xs⟩ := by
  have hx : context.toByteArray.isEmpty = context.isEmpty := by
    cases context <;> simp [ByteArray.isEmpty]
  simp only [finish, pending, h, decision, hx, if_true, Bool.false_eq_true, if_false]
  change _ = if xs.all permitted && context.isEmpty then selected (xs.find? offered) else illegal
  cases xs.all permitted && context.isEmpty
  · rfl
  · simp only [if_true, if_neg (selected_ne (xs.find? offered)).1]

theorem block_size (ctx : List UInt8) (hi lo : UInt8) (rest : List UInt8) :
    block ctx (hi :: lo :: rest) =
      if uint16 hi lo ≤ rest.length then
        remaining (decide (uint16 hi lo ≠ rest.length)) ctx.isEmpty []
          (uint16 hi lo) (rest.take (uint16 hi lo))
      else malformed := by
  by_cases h : uint16 hi lo ≤ rest.length <;>
    simp only [block, readExtensions, items, bind, StateT.bind, StateT.lift, readSize,
      Except.bind, pure, StateT.pure, Except.pure, h, if_true, if_false]
  have hl : (rest.take (uint16 hi lo)).length = uint16 hi lo := by simp [h]
  have conv : many readExtension (uint16 hi lo) (rest.take (uint16 hi lo)) =
      entries readExtension (rest.take (uint16 hi lo)) := by rw [entries, hl]
  rw [remaining, conv]
  cases he : entries readExtension (rest.take (uint16 hi lo)) with
  | error err => cases err <;> rfl
  | ok ys =>
    cases hu : uniqueExtensions ys
    · simp [require, ByteReader.require, hu, result, pending, finish, illegal]
    · by_cases hx : uint16 hi lo = rest.length
      · simp [require, ByteReader.require, hu, result, hx, decision_pending]
      · have ht : rest.drop (uint16 hi lo) ≠ [] := by
          intro hem
          have hr := congrArg List.length hem
          simp at hr
          omega
        cases hd : rest.drop (uint16 hi lo) with
        | nil => contradiction
        | cons => simp [require, ByteReader.require, hu, result, pending, hx, finish]

end Quic.OnCR
