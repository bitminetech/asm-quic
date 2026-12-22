import Expected.QuicFinMessageX86Outcome
import Expected.QuicOnFinX86Supply

namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

inductive Trace where
  | reject (events : List Event)
  | verify (initial : List Event) (mac : Quic.FinishedMac.X86_64.Trace)
      (middle : List Event) (comparison : List Quic.Equal.Registered.Event) (final : List Event)

def Outcome (base : Val) (s out : Cpu) : Prop :=
  out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
  out.regs.rax = status (pointers base s) (count s) s.mem.read ∧
  nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
  Quic.FinishedMac.Outside (bottom s) 2000 s.mem.read out.mem.read

def Run (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Trace → Prop
  | .reject events =>
    length (pointers base s) ≠ 32 ∧ events.length = 21 ∧
    ∃ out, Path base s events out ∧ Outcome base s out
  | .verify initial mac middle comparison final =>
    length (pointers base s) = 32 ∧
    ∃ a b c d out, Path base s initial a ∧ initial.length = 19 ∧
      Quic.FinishedMac.X86_64.Entry os (macPC base) a ∧
      Quic.FinishedMac.X86_64.RunTo os link (macPC base) a b mac ∧
      Path base b middle c ∧ middle.length = 173 ∧
      Quic.Equal.X86_64.Entry (equalPC base) c ∧
      Quic.Equal.X86_64.Executes (equalPC base) comparison c d ∧ comparison.length = 332 ∧
      Path base d final out ∧ final.length = 37 ∧ Outcome base s out

def EqualAt (os : OS) (link : LinkProfile) (base : Val) : Prop :=
  ∀ s t, Entry os base s ∧ Supply os link base s → Entry os base t ∧ Supply os link base t →
    Public s t → ∃ log, Run os link base s log ∧ Run os link base t log

end Quic.OnFin.X86_64
