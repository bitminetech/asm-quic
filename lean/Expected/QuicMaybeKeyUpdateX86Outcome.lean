import Expected.QuicMaybeKeyUpdateX86TimerOps

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.ExpandLabel.X86_64 (OS)
open Quic.HeapFree.Registered (Event)

inductive Trace where
  | skip (path : List Event)
  | active (front : List Event) (rotation : Quic.KeyUpdate.X86_64.Trace)
      (middle : List Event) (timer : List Quic.PTOPeriodUncapped.Event) (tail : List Event)

def Result (base : Val) (s out : Cpu) :=
  out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
  nonvolatile out = nonvolatile s ∧
  Post (bottom s) 1872 (pointers base s) s.regs.r15 s.mem.read out.mem.read

def Run (os : OS) (base : Val) (s : Cpu) : Trace → Prop
  | .skip log => ¬due (control s) ∧ log.length ≤ 20 ∧
      ∃ out, Path base s log out ∧ out.mem = s.mem ∧ Result base s out
  | .active front rotation middle timer tail =>
      due (control s) ∧ front.length ≤ 19 ∧ middle.length = 3 ∧ tail.length = 2 ∧
      ∃ t u v w out, Path base s front t ∧
        Quic.KeyUpdate.X86_64.RunTo os (updatePC base) t u rotation ∧
        Path base u middle v ∧ Quic.PhaseStart.X86_64.Runs (timerPC base) v w timer ∧
        Path base w tail out ∧ out.regs.rax = 0 ∧ Result base s out

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ log, Run os base s log ∧ Run os base t log

end Quic.MaybeKeyUpdate.X86_64
