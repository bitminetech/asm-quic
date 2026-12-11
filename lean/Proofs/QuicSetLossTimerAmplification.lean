import Expected.QuicSetLossTimerAmplification

namespace Quic.SetLossTimer.RFC9002

theorem amplificationComparison : AmplificationComparison := by
  intro received transmitted
  unfold amplificationWordComparison datagramSize
  have left := Nat.mod_add_div (3 * received.toNat) (2 ^ 64)
  have right := Nat.mod_add_div (transmitted.toNat + 1200) (2 ^ 64)
  have leftBound := Nat.mod_lt (3 * received.toNat) (by decide : 0 < (2 : Nat) ^ 64)
  have rightBound := Nat.mod_lt (transmitted.toNat + 1200) (by decide : 0 < (2 : Nat) ^ 64)
  omega

end Quic.SetLossTimer.RFC9002
