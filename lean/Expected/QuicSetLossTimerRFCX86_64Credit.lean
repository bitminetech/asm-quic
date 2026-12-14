import Expected.QuicSetLossTimerRFCX86_64Decode
import Expected.QuicSetLossTimerAmplification

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

def CreditBranchExpected : Prop :=
  ∀ receive transmit : Val,
    let product := Value.mulPair .q receive 3
    let low := Flags.addResult .q transmit 1200
    let high := Flags.adcResult .q 0 0 (Flags.addCF .q transmit 1200)
    Flags.sbbCF .q product.2 high (Flags.subCF .q product.1 low) =
      decide (3 * receive.toNat < transmit.toNat + datagramSize)

end Quic.SetLossTimer.RFC9002.X86_64
