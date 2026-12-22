import Expected.QuicOnFinARM64Exit
import Expected.QuicOnFinARM64Supply

namespace Quic.OnFin.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)

inductive Trace where
  | reject (events : List Event)
  | verify (initial : List Event) (mac : Quic.FinishedMac.ARM64.Trace)
      (middle : List Event) (comparison : List Quic.Equal.ARM64.Event) (final : List Event)

def Run (os : OS) (base delta : Address) (s : State) : Trace → Prop
  | .reject events =>
    Quic.OnFin.length (pointers base s) ≠ 32 ∧ events.length = 21 ∧
    ∃ out, Path base s events out ∧ Exit base s out
  | .verify initial mac middle comparison final =>
    Quic.OnFin.length (pointers base s) = 32 ∧
    ∃ a b c d out, Path base s initial a ∧ initial.length = 18 ∧
      Quic.FinishedMac.ARM64.Entry os (macPC base) a ∧
      Quic.FinishedMac.ARM64.RunTo os (macPC base) delta a b mac ∧
      Path base b middle c ∧ middle.length = 141 ∧
      Quic.Equal.ARM64.Entry (equalPC base) c ∧
      Quic.Equal.ARM64.Executes (equalPC base) comparison c d ∧ comparison.length = 235 ∧
      Path base d final out ∧ final.length = 17 ∧ Exit base s out

def EqualAt (os : OS) (base delta : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Supply os base delta s → Entry os base t ∧ Supply os base delta t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.OnFin.ARM64
