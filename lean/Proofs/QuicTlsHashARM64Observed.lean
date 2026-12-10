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

theorem ObservedReplay.deterministic {p : Program} {s t u : State} {a b : List Observation}
    (x : ObservedReplay p s a t) (y : ObservedReplay p s b u)
    (count : a.length = b.length) : a = b ∧ t = u := by
  induction x generalizing b u with
  | done =>
    cases y with
    | done => exact ⟨rfl, rfl⟩
    | step => simp at count
  | step first _ ih =>
    cases y with
    | done => simp at count
    | step other last =>
      cases first with
      | exec _ fetched obsA =>
        cases other with
        | exec _ got obsB =>
          cases fetched.symm.trans got
          have ⟨same, endState⟩ := ih last (by simpa only [List.length_cons, Nat.succ.injEq] using count)
          rw [← obsA, ← obsB, same]
          exact ⟨rfl, endState⟩

end Quic.TlsHash.ARM64
