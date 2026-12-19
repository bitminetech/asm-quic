import Reference.QuicOnCR
import Proofs.QuicSigalgsOkReference

namespace Quic.OnCR
open EthLib.Networking.Quic.Tls Wire
open EthLib.Networking.Encoding
open Quic.SigalgsOk (uint16 readUint16 decodeMany containsP256)

def signature : List UInt8 → Nat
  | hi :: lo :: rest =>
    if 2 ≤ rest.length ∧ rest.length % 2 = 0 ∧ uint16 hi lo = rest.length then
      if containsP256 rest then 0 else mismatch
    else malformed
  | _ => malformed

theorem signature_correct (bytes : List UInt8) (he : bytes.length ≤ 65535) :
    schemes ⟨13, bytes.toByteArray⟩ = signature bytes := by
  simp only [schemes, decodePayload, PayloadForm.type, EthLib.Base.ensure, if_pos True.intro,
    bind, Except.bind, List.size_toByteArray, List.data_toByteArray, List.toList_toArray]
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
        simp only [List.length_cons] at he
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
                simp [hp, signature, hmin, hEven, hdeclared, ← hs]
            · cases hp : entries codePoint rest with
              | ok schemes => simp [hp, Except.toOption, hEven] at hd
              | error err => simp [hp, signature, hEven]
          · by_cases hfits : uint16 hi lo ≤ rest.length
            · have hleft : rest.drop (uint16 hi lo) ≠ [] := by
                intro hd
                have hlen := congrArg List.length hd
                simp at hlen
                omega
              cases hp : entries codePoint (rest.take (uint16 hi lo)) <;>
                simp [hfits, hp, hleft, signature, hdeclared, throw, throwThe]
            · have htruncated : min (uint16 hi lo) rest.length ≠ uint16 hi lo := by omega
              simp [htruncated, signature, hdeclared]
        · have hn : ¬ (2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
            intro ⟨hmin, hdeclared⟩
            omega
          by_cases hm : 2 ≤ rest.length
          · simp [hbounds, signature, show uint16 hi lo ≠ rest.length from fun h => hn ⟨hm, h⟩]
          · simp [hbounds, signature, hm]

end Quic.OnCR
