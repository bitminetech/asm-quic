import Expected.QuicPTOPeriodUncappedBaseline

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)

def BeforeReturn (ret : Address) (xs : List PTOPeriodUncapped.Event) :=
  ∀ e ∈ xs, e.1 ≠ ret

end Quic.OnLossTimer.Registered
