import Init.Data.ByteArray.Lemmas
import Reference.QuicDerWrap

namespace Quic.DerWrap

open EthLib.Serialization.Der (headerAt)

/-- For the supported domain the emitted canonical header is accepted by ETHLIB.
The content starts after the minimum-length header and finishes at the input end. -/
def HeaderAgrees : Prop :=
  ∀ tag : UInt8, PermittedTag tag → ∀ content : List UInt8, content.length < 65536 →
    let encoded := (reference tag content).toByteArray
    headerAt encoded 0 encoded.size =
      .ok ⟨tag, 0, headerSize content.length, encoded.size⟩

theorem headerAgrees : HeaderAgrees := by
  intro tag htag content hsize
  rcases htag with ⟨htag, hzero⟩
  dsimp only
  have h2 : content.length + 1 + 1 = 2 + content.length := by omega
  have h3 : content.length + 1 + 1 + 1 = 3 + content.length := by omega
  have h4 : content.length + 1 + 1 + 1 + 1 = 4 + content.length := by omega
  have h3ok : 2 ≤ 3 + content.length := by omega
  have h4ok : 2 ≤ 4 + content.length := by omega
  have h3room : 3 + content.length - 2 ≠ 0 := by omega
  have h4room : ¬4 + content.length - 2 < 2 := by omega
  by_cases short : content.length < 128
  · simp [headerAt, reference, header, lengthOctets, headerSize, short, htag, hzero,
      Nat.mod_eq_of_lt (show content.length < 256 by omega), h2]
    rfl
  · by_cases single : content.length < 256
    · have hn : (UInt8.ofNat content.length).toNat = content.length := by
        simp [Nat.mod_eq_of_lt single]
      have hnz : UInt8.ofNat content.length ≠ 0 := by
        intro heq
        rw [heq] at hn
        simp at hn
        omega
      simp [headerAt, reference, header, lengthOctets, headerSize, short, single, htag, hzero,
        ByteArray.extract_add_one, EthLib.Base.ByteOrder.ofBE_eq_foldl, hn, hnz, h3, h3ok, h3room]
      rfl
    · have hq : (UInt8.ofNat (content.length / 256)).toNat = content.length / 256 := by
        simp [Nat.mod_eq_of_lt (show content.length / 256 < 256 by omega)]
      have hqz : UInt8.ofNat (content.length / 256) ≠ 0 := by
        intro heq
        rw [heq] at hq
        simp at hq
        omega
      simp [headerAt, reference, header, lengthOctets, headerSize, short, single, htag, hzero,
        ByteArray.extract_add_two, EthLib.Base.ByteOrder.ofBE_eq_foldl, hq, hqz, Nat.div_add_mod, h4, h4ok, h4room]
      rfl

end Quic.DerWrap
