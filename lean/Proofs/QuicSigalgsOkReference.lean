import Expected.QuicSigalgsOkReference

namespace Quic.SigalgsOk

open EthLib.Networking.Quic.Tls Wire
open EthLib.Networking.Encoding

private theorem uint16_bound (hi lo : UInt8) : uint16 hi lo < 2 ^ 16 := by
  have hh := hi.toBitVec.isLt
  have hl := lo.toBitVec.isLt
  change hi.toNat < 256 at hh
  change lo.toNat < 256 at hl
  unfold uint16
  omega

private theorem readUint16 (hi lo : UInt8) (rest : List UInt8) :
    Wire.uint 2 (hi :: lo :: rest) = .ok (uint16 hi lo, rest) := by
  change Except.ok (EthLib.Base.ByteOrder.ofBE [hi, lo], rest) = _
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl,
    uint16, Nat.mul_comm]

private theorem readPoint (hi lo : UInt8) (rest : List UInt8) :
    codePoint (hi :: lo :: rest) = .ok (⟨uint16 hi lo, uint16_bound hi lo⟩, rest) := by
  have h : uint16 hi lo < 65536 := uint16_bound hi lo
  simp [codePoint, StateT.bind, bind, pure, Except.bind, readUint16, h, StateT.pure,
    Except.pure]

private theorem pointMatch (hi lo : UInt8) :
    ((⟨uint16 hi lo, uint16_bound hi lo⟩ : CodePoint) == 0x0403) =
      (hi == 4 && lo == 3) := by
  have hh := hi.toBitVec.isLt
  have hl := lo.toBitVec.isLt
  change hi.toNat < 256 at hh
  change lo.toNat < 256 at hl
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true]
  rw [Fin.ext_iff]
  change (uint16 hi lo = 1027) ↔ _
  rw [← UInt8.toNat_inj, ← UInt8.toNat_inj (a := lo)]
  change (uint16 hi lo = 1027) ↔ hi.toNat = 4 ∧ lo.toNat = 3
  unfold uint16
  omega

private theorem decodeMany (bytes : List UInt8) (fuel : Nat) (hf : bytes.length ≤ fuel) :
    (Wire.many codePoint fuel bytes).toOption.map (fun codes => codes.contains 0x0403) =
      if bytes.length % 2 = 0 then some (containsP256 bytes) else none := by
  match bytes with
  | [] => cases fuel <;> rfl
  | [hi] =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := by simp at hf; exact ⟨fuel - 1, by omega⟩
    rfl
  | hi :: lo :: rest =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := by simp at hf; exact ⟨fuel - 1, by omega⟩
    have hn : rest.length ≤ n := by simp at hf; omega
    have ih := decodeMany rest n hn
    simp only [Wire.many, readPoint, bind, Except.bind]
    rw [show (hi :: lo :: rest).length % 2 = rest.length % 2 by simp; omega]
    cases h : Wire.many codePoint n rest with
    | error err =>
      have hodd : rest.length % 2 = 1 := by simpa [h, Except.toOption] using ih
      simp [hodd, Except.toOption]
    | ok points =>
      have hmatch : rest.length % 2 = 0 ∧ points.contains 1027 = containsP256 rest := by
        rw [h] at ih
        by_cases he : rest.length % 2 = 0 <;> simp [Except.toOption, he] at ih ⊢
        exact ih
      simp only [hmatch.1, if_pos, pure, Except.pure, Except.toOption, Option.map_some,
        Option.some.injEq, List.contains_cons, containsP256, hmatch.2]
      rw [BEq.comm (a := (1027 : CodePoint)), pointMatch]
termination_by bytes.length

theorem reference_correct : ReferenceExpected := by
  intro bytes
  simp only [offersP256, decodePayload, PayloadForm.type, EthLib.Base.ensure, if_pos True.intro,
    bind, Except.bind, List.size_toByteArray, List.data_toByteArray, List.toList_toArray]
  by_cases he : bytes.length ≤ 65535
  · simp [he]
    cases bytes with
    | nil => rfl
    | cons hi tail =>
      cases tail with
      | nil => rfl
      | cons lo rest =>
        simp [exact, readPayload, items, blob, readUint16, require, ByteReader.require,
          ByteReader.bytes, StateT.bind, StateT.pure, StateT.lift, bind, pure, Except.bind,
          Except.pure, Except.mapError]
        have hmax : rest.length ≤ 65533 := by simp at he; omega
        by_cases hbounds : 2 ≤ uint16 hi lo ∧ uint16 hi lo ≤ 65534
        · simp only [hbounds]
          by_cases hdeclared : uint16 hi lo = rest.length
          · simp only [hdeclared]
            have hd := decodeMany rest rest.length (Nat.le_refl _)
            rw [← entries] at hd
            by_cases hEven : rest.length % 2 = 0
            · cases hp : entries codePoint rest with
              | error err => simp [hp, Except.toOption, hEven] at hd
              | ok schemes =>
                have hs : schemes.contains 1027 = containsP256 rest := by
                  simpa [hp, Except.toOption, hEven] using hd
                have hmin : 2 ≤ rest.length := hdeclared ▸ hbounds.1
                simpa [hp, wireOffers, hmin, hmax, hEven, hdeclared] using hs
            · cases hp : entries codePoint rest with
              | ok schemes => simp [hp, Except.toOption, hEven] at hd
              | error err => simp [hp, wireOffers, hEven]
          · by_cases hfits : uint16 hi lo ≤ rest.length
            · have hleft : rest.drop (uint16 hi lo) ≠ [] := by
                intro hd
                have hlen := congrArg List.length hd
                simp at hlen
                omega
              cases hp : entries codePoint (rest.take (uint16 hi lo)) <;>
                simp [hfits, hp, hleft, wireOffers, hdeclared, throw, throwThe]
            · have htruncated : min (uint16 hi lo) rest.length ≠ uint16 hi lo := by omega
              simp [htruncated, wireOffers, hdeclared]
        · have hn : ¬ (2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
            intro ⟨hmin, hdeclared⟩
            omega
          by_cases hm : 2 ≤ rest.length
          · simp [hbounds, wireOffers, show uint16 hi lo ≠ rest.length from fun h => hn ⟨hm, h⟩]
          · simp [hbounds, wireOffers, hm]
  · cases bytes with
    | nil => simp at he
    | cons hi tail =>
      cases tail with
      | nil => simp at he
      | cons lo rest =>
        have ho : ¬ rest.length ≤ 65533 := by simp at he; omega
        simp [wireOffers, ho]

end Quic.SigalgsOk
