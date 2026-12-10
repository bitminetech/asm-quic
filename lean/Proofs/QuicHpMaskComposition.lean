import Expected.QuicHpMaskComposition

namespace Quic.HpMask

theorem ctr_mask : CtrMaskExpected := by
  intro profile slide code exec entry observation exit key sample guarantee ready runs
    keyBytes counterBytes inputBytes
  obtain ⟨_, _, status, _, _, _, _, output, _⟩ := guarantee.result entry observation exit ready runs
  exact ⟨status, by rw [output, keyBytes, counterBytes, inputBytes, zeroCtrBlock]⟩

end Quic.HpMask
