import Expected.QuicExpandLabelX86Outcome

namespace Quic.ExpandLabel.X86_64
open X86
open Quic.HkdfExtract.X86_64 (Run)

def RunTo (os : OS) (base : Val) (s out : Cpu) (trace : Trace) : Prop :=
  let child := hmacPC (win os) base
  ∃ t u, Outer base s trace.before t ∧
    Run child (grants child (bottom s)) t trace.expand u ∧
    Outer base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 155 ∧ trace.expand.length ≤ 95000 ∧ steps trace.after ≤ 91 ∧
    (∀ x ∈ trace.before, Safe base s x) ∧ (∀ x ∈ trace.after, Safe base s x)

end Quic.ExpandLabel.X86_64
