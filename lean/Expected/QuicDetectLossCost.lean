import Expected.QuicDetectLossStorage

namespace Quic.DetectLoss.Registered

/-- The history cursor advances monotonically across packet number spaces.
    Each occupied slot can retire one packet with up to six references. -/
def budget (p : Buffers) (x : Expected.Input) : Nat :=
  384 + x.occupied.length * (224 + (160 + 6 * (2240 + 2448 * p.extent))) + 20 * x.history.length

end Quic.DetectLoss.Registered
