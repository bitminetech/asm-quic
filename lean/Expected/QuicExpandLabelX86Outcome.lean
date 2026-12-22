import Expected.QuicExpandLabelX86Rights

namespace Quic.ExpandLabel.X86_64
open X86
open Quic.HkdfExtract.X86_64 (Run)

structure Trace where
  before : List Segment
  expand : List Crypto.X86_64.Event
  after : List Segment

def Executes (os : OS) (base : Val) (s : Cpu) (trace : Trace) : Prop :=
  let child := hmacPC (win os) base
  ∃ t u out, Outer base s trace.before t ∧
    Run child (grants child (bottom s)) t trace.expand u ∧
    Outer base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 155 ∧ trace.expand.length ≤ 95000 ∧ steps trace.after ≤ 91 ∧
    (∀ x ∈ trace.before, Safe base s x) ∧ (∀ x ∈ trace.after, Safe base s x)

def EqualAt (os : OS) (base : Val) :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ trace, Executes os base s trace ∧ Executes os base t trace

end Quic.ExpandLabel.X86_64
