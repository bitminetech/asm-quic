import Expected.QuicHkdfExtractX86Rights

namespace Quic.HkdfExtract.X86_64
open X86
open Quic.HeapFree.Registered (Event)

structure Trace where
  before : List Segment
  extract : List Crypto.X86_64.Event
  after : List Event

def Executes (os : OS) (base : Val) (s : Cpu) (trace : Trace) : Prop :=
  let child := hmacPC (win os) base
  ∃ t u out, Outer base s trace.before t ∧
    Run child (grants child (bottom s) s.regs.rdx) t trace.extract u ∧
    Path base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 224 ∧ trace.extract.length ≤ 21027 ∧ trace.after.length = 8 ∧
    (∀ x ∈ trace.before, Safe base s x) ∧ Safe base s (.body trace.after)

def EqualAt (os : OS) (base : Val) :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ trace, Executes os base s trace ∧ Executes os base t trace

end Quic.HkdfExtract.X86_64
