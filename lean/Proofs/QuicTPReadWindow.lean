import Proofs.QuicTPRead
import Reference.QuicVget

namespace Quic.TPRead
open EthLib.Networking.Quic

/-- Bytes copied into the local slot before a vget call. -/
def window (wire : Wire) := wire.take 8

def width : Wire → Nat
  | [] => 0
  | b :: _ => Varint.tailLength (Varint.selector b) + 1

theorem tail_bound (b : UInt8) : Varint.tailLength (Varint.selector b) ≤ 7 := by
  generalize Varint.selector b = w
  exact (show ∀ w, Varint.tailLength w ≤ 7 by decide +kernel) w

theorem clipped (b : UInt8) (xs : Wire) :
    (xs.take 7).take (Varint.tailLength (Varint.selector b)) =
    xs.take (Varint.tailLength (Varint.selector b)) := by
  rw [List.take_take,Nat.min_eq_left (tail_bound b)]

theorem window_read (wire : Wire) :
    Vget.reference (window wire) =
    match (Varint.decodeList wire).toOption with
    | none => .error 2
    | some (n,_) => .ok (width wire, n.val, (window wire).drop (width wire)) := by
  cases wire with
  | nil => rfl
  | cons b xs =>
    have le := tail_bound b
    simp only [Vget.reference,window,List.take_succ_cons,Varint.decodeList,clipped,width]
    by_cases h : (xs.take (Varint.tailLength (Varint.selector b))).length =
        Varint.tailLength (Varint.selector b)
    · simp [h,Except.toOption]
      simp only [List.length_take] at h
      omega
    · simp only [dif_neg h]
      rfl

theorem decoded_rest {wire xs : Wire} {n : Varint}
    (ok : (Varint.decodeList wire).toOption = some (n,xs)) :
    0 < width wire ∧ width wire ≤ (window wire).length ∧ wire.drop (width wire) = xs := by
  cases wire with
  | nil => contradiction
  | cons b ys =>
    rw [Varint.decodeList] at ok
    split at ok
    · rename_i len
      simp only [List.length_take] at len
      simp [Except.toOption] at ok
      obtain ⟨_,rfl⟩ := ok
      have := tail_bound b
      simp [window,width]
      omega
    · contradiction

/-- The assembly advances the original cursor by the returned count.
    Bytes beyond the private slot are still part of the unread suffix. -/
def advance (wire : Wire) : Option (Nat × Wire) :=
  (Vget.reference (window wire)).toOption.map fun (count,v,_) => (v,wire.drop count)

theorem advance_eq (wire : Wire) :
    advance wire = (Varint.decodeList wire).toOption.map (fun (v,xs) => (v.val,xs)) := by
  rw [advance,window_read]
  cases h : (Varint.decodeList wire).toOption with
  | none => rfl
  | some x =>
    obtain ⟨v,xs⟩ := x
    simp [Except.toOption,(decoded_rest h).2.2]

def readField (wire : Wire) : Option (Nat × Wire × Wire) := do
  let (id, afterTag) ← advance wire
  let (size, body) ← advance afterTag
  guard (size ≤ body.length)
  return (id,body.take size,body.drop size)

theorem readField_eq (wire : Wire) : readField wire = field wire := by
  unfold readField field
  rw [advance_eq]
  cases a : (Varint.decodeList wire).toOption with
  | none => rfl
  | some tag =>
    obtain ⟨v,xs⟩ := tag
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,advance_eq]
    cases b : (Varint.decodeList xs).toOption with
    | none => rfl
    | some len =>
      obtain ⟨n,ys⟩ := len
      have fits : (ys.take n.val).length = n.val ↔ n.val ≤ ys.length := by
        rw [List.length_take]; omega
      simp only [Option.map_some,Option.bind_some,guard,fits]

theorem cursor_safe {a endPtr : Nat} {wire rest : Wire} {n : Nat}
    (ok : advance wire = some (n,rest)) (span : a + wire.length = endPtr)
    (fit : endPtr < 2^64) :
    a < a + width wire ∧ a + width wire < 2^64 ∧
    a + width wire + rest.length = endPtr ∧
    (∀ i < (window wire).length, a + i < endPtr ∧ i < 8) := by
  rw [advance_eq] at ok
  cases d : (Varint.decodeList wire).toOption with
  | none => simp [d] at ok
  | some z =>
    obtain ⟨v,xs⟩ := z
    obtain ⟨lo,hi,r⟩ := decoded_rest d
    simp [d] at ok
    obtain ⟨_,rfl⟩ := ok
    rw [← r, List.length_drop]
    simp only [window,List.length_take] at hi ⊢
    refine ⟨by omega,by omega,by omega,?_⟩
    intro i hi
    omega

theorem exact_integer (v : Wire) :
    (do
      let (n,rest) ← advance v
      guard rest.isEmpty
      pure n : Option Nat) =
    (do
      let (n,[]) ← (Varint.decodeList v).toOption | none
      pure n.val : Option Nat) := by
  rw [advance_eq]
  cases (Varint.decodeList v).toOption with
  | none => rfl
  | some x =>
    obtain ⟨n,xs⟩ := x
    cases xs <;> rfl

theorem copy_size (wire : Wire) :
    (window wire).length = min wire.length 8 := by
  simp [window,Nat.min_comm]

theorem copy_byte (wire : Wire) (i : Nat) (h : i < (window wire).length) :
    (window wire)[i] = wire[i]'(by rw [copy_size] at h; omega) :=
  List.getElem_take

end Quic.TPRead
