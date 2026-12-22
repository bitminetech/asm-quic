import Expected.QuicAppKeysX86Invoke
import Expected.QuicHkdfExtractX86Outcome
namespace Quic.HkdfExtract.X86_64
open X86
open Quic.HeapFree.Registered (Event)

def RunTo (os : OS) (base : Val) (s out : Cpu) (trace : Trace) : Prop :=
  let child := hmacPC (win os) base
  ∃ t u, Outer base s trace.before t ∧
    Run child (grants child (bottom s) s.regs.rdx) t trace.extract u ∧
    Path base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 224 ∧ trace.extract.length ≤ 21027 ∧ trace.after.length = 8 ∧
    (∀ x ∈ trace.before, Safe base s x) ∧ Safe base s (.body trace.after)

end Quic.HkdfExtract.X86_64
