import Expected.QuicSetLossTimerRFCRISCV64CreditMultiply
import Expected.QuicSetLossTimerAmplification

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

def creditCarry (sent : Word) : Word := if (sent + 1200).toNat < sent.toNat then 1 else 0

def CreditComparisonExpected : Prop :=
  ∀ received sent : Word,
    (highProduct received).toNat < (creditCarry sent).toNat ∨
      (highProduct received = creditCarry sent ∧ (lowProduct received).toNat < (sent + 1200).toNat)
      ↔ 3 * received.toNat < sent.toNat + datagramSize

end Quic.SetLossTimer.RFC9002.RISCV64
