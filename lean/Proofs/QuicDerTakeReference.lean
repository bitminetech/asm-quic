import Expected.QuicDerTakeReference
import Proofs.QuicDerNextReference

namespace Quic.DerTake

/-- The capped header adapter agrees with the independent tag-filtered requirements. -/
theorem reference_correct : ReferenceExpected := by
  intro input tag
  unfold bounded
  rw [← DerNext.reference_correct input]
  unfold reference DerNext.reference
  cases read : EthLib.Serialization.Der.headerAt input 0 input.size with
  | error e => rfl
  | ok h =>
    by_cases within : h.stop - h.start ≤ 65535 <;>
      by_cases tagEquals : h.tag.toNat = tag.toNat <;>
      simp [within, tagEquals, bind]

theorem bounded_reject_tag (input : ByteArray) (tag : UInt64)
    (mismatch : (DerNext.byte input 0).toNat ≠ tag.toNat) :
    bounded input tag = none := by
  unfold bounded DerNext.bounded
  dsimp only
  split
  · rfl
  · cases field : DerNext.lengthField input with
    | none => rfl
    | some p =>
      rcases p with ⟨start, len⟩
      by_cases fits : input.size < start + len <;> simp [bind, fits, mismatch]

end Quic.DerTake
