import Expected.QuicAppKeysARM64Invoke
import Expected.QuicHkdfExtractARM64Outcome

namespace Quic.HkdfExtract.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Crypto.ARM64.Imported (InstructionObservation)

def RunTo (os : OS) (base : Address) (s out : State) (trace : Trace) : Prop :=
  ∃ t u, Outer (win os) base s trace.before t ∧
    Run (hmacPC (win os) base) t trace.extract u ∧
    Path (win os) base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 185 ∧ trace.extract.length ≤ 21746 ∧ trace.after.length = 8

end Quic.HkdfExtract.ARM64
