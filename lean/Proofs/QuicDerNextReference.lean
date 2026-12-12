import Expected.QuicDerNextReference
import Init.Data.ByteArray.Lemmas
import Init.Data.Array.Lemmas

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace Quic.DerNext
open EthLib.Serialization.Der (headerAt)
open EthLib.Base.ByteOrder (ofBE)

private theorem getByte (input : ByteArray) (i : Nat) (hi : i < input.size) :
    byte input i = input[i] := by
  change (if h : i < input.size then some input[i] else none).getD 0 = _
  simp [hi]

private theorem getExtract (input : ByteArray) (count : Nat) (h : 2 + count ≤ input.size) :
    ∃ l : List UInt8, (input.extract 2 (2 + count)).data.toList = l ∧ l.length = count ∧
      ∀ j (hj : j < l.length), l[j] = byte input (2 + j) := by
  let l := (input.extract 2 (2 + count)).data.toList
  have size : (input.extract 2 (2 + count)).size = count := by
    rw [ByteArray.size_extract, Nat.min_eq_left h]
    omega
  refine ⟨l, rfl, ?_, ?_⟩
  · exact size
  · intro j hj
    change j < (input.extract 2 (2 + count)).size at hj
    rw [size] at hj
    rw [getByte input _ (by omega)]
    simp [l]
    rfl

private theorem ofBE_cons (b : UInt8) (rest : List UInt8) :
    ofBE (b :: rest) = 256 ^ rest.length * b.toNat + ofBE rest := by
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl, List.foldl_cons, EthLib.Base.ByteOrder.foldl_ofBE]
  simp

private theorem largeBE (b : UInt8) (rest : List UInt8) (hb : b ≠ 0)
    (hn : 2 ≤ rest.length) : 65535 < ofBE (b :: rest) := by
  rw [ofBE_cons]
  have hb' : 1 ≤ b.toNat := by
    have : b.toNat ≠ 0 := fun h => hb (UInt8.toNat_inj.mp h)
    omega
  have hp : 256 ^ 2 ≤ 256 ^ rest.length := Nat.pow_le_pow_right (by decide) hn
  have hm : 256 ^ rest.length ≤ 256 ^ rest.length * b.toNat := by
    simpa using Nat.mul_le_mul_left (256 ^ rest.length) hb'
  omega

private def finish (input : ByteArray) (tag : UInt8) (pair : Option (Nat × Nat)) :
    Option Content := do
  let (start, len) ← pair
  if input.size < start + len then none
  else some ⟨tag, start, start + len⟩

theorem reference_correct : ReferenceExpected := by
  intro input
  unfold reference bounded headerAt
  by_cases hn : input.size < 2
  · have h : ¬ (0 + 2 ≤ input.size ∧ input.size ≤ input.size) := by omega
    rw [dif_neg h]
    simp only [hn, true_or, if_true]
  · have h2 : 2 ≤ input.size := by omega
    have tag := getByte input 0 (by omega)
    have first := getByte input 1 (by omega)
    have valid : 0 + 2 ≤ input.size ∧ input.size ≤ input.size := ⟨h2, Nat.le_refl _⟩
    rw [dif_pos valid]
    simp only [Nat.zero_add, Nat.sub_zero, ← tag, ← first]
    by_cases htag : (byte input 0).toNat % 32 = 31 ∨ byte input 0 = 0
    · have bad : input.size < 2 ∨ byte input 0 = 0 ∨ (byte input 0).toNat % 32 = 31 :=
        .inr htag.symm
      rw [if_pos htag, if_pos bad]
      rfl
    · have notBad : ¬ (input.size < 2 ∨ byte input 0 = 0 ∨ (byte input 0).toNat % 32 = 31) := by
        exact fun e => e.elim hn (fun e => htag e.symm)
      change _ = if _ then _ else finish input (byte input 0) (lengthField input)
      simp only [if_neg notBad, if_neg htag]
      let n := (byte input 1).toNat
      by_cases hs : n < 128
      · change (byte input 1).toNat < 128 at hs
        by_cases fit : input.size < 2 + (byte input 1).toNat
        · simp [lengthField, finish, hs, fit, bind, pure, Except.bind, Except.pure]
        · have cap : (byte input 1).toNat ≤ 65535 := by omega
          simp [lengthField, finish, hs, fit, cap, bind, pure, Except.bind, Except.pure]
      · change ¬ (byte input 1).toNat < 128 at hs
        rw [if_neg hs]
        let m := (byte input 1).toNat
        let count := m - 128
        simp only [lengthField, if_neg hs]
        change _ = finish input (byte input 0)
          (if m = 129 ∧ 3 ≤ input.size ∧ 128 ≤ (byte input 2).toNat then
            some (3, (byte input 2).toNat)
          else if m = 130 ∧ 4 ≤ input.size ∧ 0 < (byte input 2).toNat then
            some (4, 256 * (byte input 2).toNat + (byte input 3).toNat)
          else none)
        have mb : m < 256 := (byte input 1).toNat_lt
        by_cases reserved : count = 0 ∨ count = 127
        · have non1 : m ≠ 129 := by dsimp [count] at reserved; omega
          have non2 : m ≠ 130 := by dsimp [count] at reserved; omega
          rw [if_pos reserved]
          rw [if_neg (show ¬ (m = 129 ∧ _) from fun h => non1 h.1),
            if_neg (show ¬ (m = 130 ∧ _) from fun h => non2 h.1)]
          rfl
        · have available (h : input.size - 2 < count) :
              ¬ (m = 129 ∧ 3 ≤ input.size) ∧ ¬ (m = 130 ∧ 4 ≤ input.size) := by
            dsimp [count] at h
            omega
          by_cases truncated : input.size - 2 < count
          · have ⟨no1, no2⟩ := available truncated
            rw [if_neg reserved, if_pos truncated]
            rw [if_neg (show ¬ (m = 129 ∧ 3 ≤ input.size ∧ _) from fun ⟨a,b,_⟩ => no1 ⟨a,b⟩),
              if_neg (show ¬ (m = 130 ∧ 4 ≤ input.size ∧ _) from fun ⟨a,b,_⟩ => no2 ⟨a,b⟩)]
            rfl
          · have fits : 2 + count ≤ input.size := by omega
            obtain ⟨l, ext, size, get⟩ := getExtract input count fits
            change (input.extract 2 (2 + count)).data.toList = l at ext
            rw [if_neg reserved, if_neg truncated, ext]
            simp only [bind, pure, Except.bind, Except.pure]
            cases l with
            | nil =>
              simp at size
              exact (reserved (.inl size.symm)).elim
            | cons high tail =>
              have firstHigh : high = byte input 2 := by simpa using get 0 (by simp)
              subst high
              have positive : 0 < count := by simp at size; omega
              have zeroIff : byte input 2 = 0 ↔ (byte input 2).toNat = 0 :=
                ⟨fun h => by rw [h]; decide, fun h => UInt8.toNat_inj.mp h⟩
              by_cases small : count = 1
              · have one : m = 129 := by dsimp [count] at small; omega
                have enough : 3 ≤ input.size := by omega
                have tailEmpty : tail = [] := by simpa [small] using size
                subst tail
                have bigEndian : ofBE [byte input 2] = (byte input 2).toNat := by
                  simp [ofBE_cons, EthLib.Base.ByteOrder.ofBE_eq_foldl]
                have cap : (byte input 2).toNat ≤ 65535 := by
                  have := (byte input 2).toNat_lt
                  omega
                have width : 2 + ((byte input 1).toNat - 128) = 3 := by change 2 + count = 3; omega
                simp only [List.cons.injEq, bigEndian]
                change _ = finish input (byte input 0)
                  (if m = 129 ∧ 3 ≤ input.size ∧ 128 ≤ (byte input 2).toNat then _
                    else if m = 130 ∧ _ then _ else _)
                by_cases minimal : (byte input 2).toNat < 128
                · have short : ¬ 128 ≤ (byte input 2).toNat := by omega
                  by_cases z : byte input 2 = 0 <;>
                    simp [z, short, minimal, one, finish, bind]
                · have z : byte input 2 ≠ 0 := fun h => minimal (by simp [h])
                  by_cases fit : input.size < 3 + (byte input 2).toNat <;>
                    simp [z, minimal, one, enough, width, fit, cap, finish, bind, pure,
                      Except.bind, Except.pure, Nat.le_of_not_gt minimal]
              · by_cases medium : count = 2
                · have two : m = 130 := by dsimp [count] at medium; omega
                  have enough : 4 ≤ input.size := by omega
                  have width : 2 + ((byte input 1).toNat - 128) = 4 := by change 2 + count = 4; omega
                  cases tail with
                  | nil => simp [medium] at size
                  | cons low tail =>
                    have rest : tail = [] := by simpa [medium] using size
                    have lowEq : low = byte input 3 := by simpa using get 1 (by simp)
                    subst tail
                    subst low
                    have bigEndian : ofBE [byte input 2, byte input 3] =
                        256 * (byte input 2).toNat + (byte input 3).toNat := by
                      simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]
                    rw [bigEndian]
                    by_cases z : byte input 2 = 0
                    · simp [z, two, finish, bind]
                    · have hi : 0 < (byte input 2).toNat := Nat.pos_of_ne_zero (fun h => z (zeroIff.mpr h))
                      have min : ¬ 256 * (byte input 2).toNat + (byte input 3).toNat < 128 := by omega
                      have cap : 256 * (byte input 2).toNat + (byte input 3).toNat ≤ 65535 := by
                        have := (byte input 2).toNat_lt
                        have := (byte input 3).toNat_lt
                        omega
                      by_cases fit : input.size < 4 + (256 * (byte input 2).toNat + (byte input 3).toNat) <;>
                        simp [z, two, enough, hi, min, width, fit, cap, finish, bind, Nat.add_assoc]
                · have no1 : m ≠ 129 := by dsimp [count] at small; omega
                  have no2 : m ≠ 130 := by dsimp [count] at medium; omega
                  rw [if_neg (show ¬ (m = 129 ∧ _) from fun h => no1 h.1),
                    if_neg (show ¬ (m = 130 ∧ _) from fun h => no2 h.1)]
                  by_cases z : byte input 2 = 0
                  · simp [z, finish]
                  · have big : 65535 < ofBE (byte input 2 :: tail) := largeBE _ _ z (by simp at size; omega)
                    have min : ¬ ofBE (byte input 2 :: tail) < 128 := by omega
                    by_cases fit : input.size < 2 + ((byte input 1).toNat - 128) + ofBE (byte input 2 :: tail)
                    · simp [z, min, fit, finish]
                    · have capacity : ¬ ofBE (byte input 2 :: tail) ≤ 65535 := by omega
                      simp [z, min, fit, capacity, finish]

end Quic.DerNext
