import Expected.QuicSetLossTimerRFCARM64Observed

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event)

def DeterminismExpected : Prop :=
  ∀ (base : Word) (s t u : State) (first second : List Event),
    LinkedFetched base s first t → LinkedFetched base s second u →
    first.length = second.length → t = u

end Quic.SetLossTimer.RFC9002.ARM64
