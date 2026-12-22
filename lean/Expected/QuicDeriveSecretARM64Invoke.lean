import Expected.QuicExpandLabelARM64Outcome
namespace Quic.ExpandLabel.ARM64
open Arm64 Quic.Baseline

def RunTo (os : OS) (base : Address) (s out : State) (trace : Trace) :=
  ∃ t u, Outer (win os) base s trace.before t ∧
    Quic.HkdfExtract.ARM64.Run (hmacPC (win os) base) t trace.expand u ∧
    Outer (win os) base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 263 ∧ trace.expand.length ≤ 48294 ∧ steps trace.after ≤ 110

end Quic.ExpandLabel.ARM64
