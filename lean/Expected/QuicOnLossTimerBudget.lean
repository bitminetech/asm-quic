import Expected.QuicOnLossTimerOutcome
import Expected.QuicDetectLossCost

namespace Quic.OnLossTimer.Registered
open Quic.Put24.Contract (Profile)

/-- Retired instructions. The fixed terms cover the prologue, both three-space
    scans, all space and PTO helpers, dispatch, timer selection and epilogue.
    The variable work is charged to the decoded occupied records. -/
def budget (p : Profile) (b : Buffers) : Work → Nat
  | .loss _ x _ => 704 + DetectLoss.Registered.budget (detector p b) x + 13*x.occupied.length
  | .probe _ r => 1280 + CryptoUnacked.workBound r.count

end Quic.OnLossTimer.Registered
