import Reference.QuicDerNext
import Proofs.QuicCertExtsWalk
import Init.Data.ByteArray.Lemmas

set_option maxRecDepth 4096
namespace Quic.CertExts
open EthLib.Serialization.Der

private def lengths (first : UInt8) (left : Nat) (bytes : List UInt8) :
    Except Error (Nat × Nat) := do
  if first.toNat < 128 then pure (first.toNat, 2)
  else
    let count := first.toNat - 128
    if count = 0 ∨ count = 127 then throw (.length first)
    if left - 2 < count then throw (.truncated (2 + count) left)
    match bytes with
    | [] => throw (.length first)
    | head :: _ =>
      if head = 0 then throw (.length first)
      let length := EthLib.Base.ByteOrder.ofBE bytes
      if length < 128 then throw (.length first)
      pure (length, 2 + count)

private def decode (tag first : UInt8) (pos left : Nat) (bytes : List UInt8) :
    Except Error Header := do
  if tag.toNat % 32 = 31 ∨ tag = 0 then throw (.tag none tag)
  let (length, header) ← lengths first left bytes
  if left < header + length then throw (.truncated (header + length) left)
  return ⟨tag, pos, pos + header, pos + header + length⟩

private theorem header_eq (input : ByteArray) (p : Nat) (h : p + 2 ≤ input.size) :
    headerAt input p input.size =
      decode input[p] input[p+1] p (input.size - p)
        (input.extract (p+2) (p+2+(input[p+1].toNat-128))).data.toList := by
  unfold headerAt
  rw [dif_pos ⟨h,Nat.le_refl _⟩]
  dsimp only [decode,lengths]
  generalize (input.extract (p+2) (p+2+(input[p+1].toNat-128))).data.toList = bytes
  generalize input[p] = t
  generalize input[p+1] = b
  generalize input.size - p = n
  by_cases zero : t.toNat % 32 = 31 ∨ t = 0
  · simp only [if_pos zero]
    rfl
  simp only [if_neg zero]
  by_cases short : b.toNat < 128
  · simp only [if_pos short]
  simp only [if_neg short]
  by_cases bad : b.toNat - 128 = 0 ∨ b.toNat - 128 = 127
  · simp only [if_pos bad]
    rfl
  simp only [if_neg bad]
  by_cases small : n - 2 < b.toNat - 128
  · simp only [if_pos small]
    rfl
  simp only [if_neg small]
  cases bytes with
  | nil => rfl
  | cons head rest =>
    simp only
    by_cases leading : head = 0
    · simp only [if_pos leading]
      rfl
    simp only [if_neg leading]
    by_cases invalid : EthLib.Base.ByteOrder.ofBE (head :: rest) < 128
    · simp only [if_pos invalid]
      rfl
    simp only [if_neg invalid]
    rfl

private theorem length_min (b : UInt8) (n : Nat) (xs : List UInt8)
    (l k : Nat) (h : lengths b n xs = .ok (l,k)) : 2 ≤ k := by
  unfold lengths at h
  by_cases short : b.toNat < 128
  · rw [if_pos short] at h
    cases h
    exact Nat.le_refl _
  rw [if_neg short] at h
  by_cases bad : b.toNat - 128 = 0 ∨ b.toNat - 128 = 127
  · rw [if_pos bad] at h
    contradiction
  rw [if_neg bad] at h
  by_cases small : n - 2 < b.toNat - 128
  · rw [if_pos small] at h
    contradiction
  rw [if_neg small] at h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    dsimp only at h
    by_cases zero : x = 0
    · rw [if_pos zero] at h
      contradiction
    rw [if_neg zero] at h
    by_cases invalid : EthLib.Base.ByteOrder.ofBE (x :: xs) < 128
    · rw [if_pos invalid] at h
      contradiction
    rw [if_neg invalid] at h
    cases h
    omega

def shift (p : Nat) (v : Header) : Header :=
  ⟨v.tag,p+v.offset,p+v.start,p+v.stop⟩

private theorem decode_shift (t b : UInt8) (p n : Nat) (xs ys : List UInt8)
    (eq : b.toNat - 128 ≤ n - 2 → xs = ys) :
    decode t b p n xs = (decode t b 0 n ys).map (shift p) := by
  have same : lengths b n xs = lengths b n ys := by
    by_cases h : b.toNat - 128 ≤ n - 2
    · rw [eq h]
    · unfold lengths
      simp only [if_pos (Nat.lt_of_not_ge h)]
      split
      · rfl
      split <;> rfl
  unfold decode
  split
  · rfl
  rw [same]
  cases lengths b n ys with
  | error => rfl
  | ok q =>
    rcases q with ⟨l,k⟩
    simp [bind, Except.bind, pure, Except.pure, Except.map, shift, Nat.add_assoc]
    split <;> rfl

theorem header_shift (input : ByteArray) (p : Nat) :
    headerAt input p input.size =
      (headerAt (input.extract p input.size) 0 (input.extract p input.size).size).map
        (shift p) := by
  have size : (input.extract p input.size).size = input.size - p := by
    simp [ByteArray.size_extract]
  by_cases h : p + 2 ≤ input.size
  · rw [header_eq _ _ h,header_eq _ 0 (by omega)]
    simp only [ByteArray.getElem_extract, Nat.add_zero, size, Nat.sub_zero]
    apply decode_shift
    intro ok
    rw [ByteArray.extract_extract]
    simp only [Nat.zero_add, Nat.add_assoc]
    rw [Nat.min_eq_left (by omega)]
    rfl
  · have small : ¬ (0 + 2 ≤ (input.extract p input.size).size ∧
        (input.extract p input.size).size ≤ (input.extract p input.size).size) := by omega
    unfold headerAt
    rw [dif_neg (fun g => h g.1), dif_neg small, size, Nat.sub_zero]
    rfl

theorem bounds {input : ByteArray} {p : Nat} {v : Header}
    (h : headerAt input p input.size = .ok v) :
    v.offset = p ∧ p + 2 ≤ v.start ∧ v.start ≤ v.stop ∧ v.stop ≤ input.size := by
  by_cases enough : p + 2 ≤ input.size
  · rw [header_eq _ _ enough] at h
    unfold decode at h
    split at h
    · cases h
    generalize hlen : lengths _ _ _ = pair at h
    cases pair with
    | error => cases h
    | ok q =>
      rcases q with ⟨l,k⟩
      have min := length_min _ _ _ _ _ hlen
      simp only [bind, Except.bind] at h
      by_cases bad : input.size - p < k + l
      · rw [if_pos bad] at h
        contradiction
      rw [if_neg bad] at h
      cases h
      dsimp only
      omega
  · unfold headerAt at h
    rw [dif_neg (fun g => enough g.1)] at h
    cases h

end Quic.CertExts
