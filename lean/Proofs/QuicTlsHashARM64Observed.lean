import Expected.QuicTlsHashARM64Trace

namespace Quic.TlsHash.ARM64
open Arm64

theorem observed_steps {p : Program} {s t : State} {trace : List Observation}
    (execution : ObservedReplay p s trace t) : Steps p s t := by
  induction execution with
  | done => exact .refl _
  | step one _ ih =>
    cases one with
    | exec running fetched _ => exact .step (.exec running fetched) ih

theorem ObservedReplay.trans {p : Program} {s t u : State} {a b : List Observation}
    (first : ObservedReplay p s a t) (second : ObservedReplay p t b u) :
    ObservedReplay p s (a ++ b) u := by
  induction first with
  | done => exact second
  | step one _ ih => exact .step one (ih second)

end Quic.TlsHash.ARM64
