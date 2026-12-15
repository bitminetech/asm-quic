import Expected.QuicSetLossTimerRFCX86_64PeriodStatus
import Expected.QuicSetLossTimerRFCX86_64ProbeGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

inductive AllFetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : AllFetched base s [] s
  | timer {s u t : Cpu} {head tail : List Event} :
      Fetched base s head u → AllFetched base u tail t → AllFetched base s (head ++ tail) t
  | space {s u t : Cpu} {head tail : List Event} :
      Quic.Space.X86_64.Fetched (spaceBase base) s head u → AllFetched base u tail t →
        AllFetched base s (head ++ tail) t
  | period {s u t : Cpu} {head tail : List Event} :
      Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) s head u → AllFetched base u tail t →
        AllFetched base s (head ++ tail) t

def periodResultMemory (base : Val) (anti : Bool) (s : Cpu) : Mem :=
  match (Quic.PTOPeriodUncapped.result (periodWords s anti)).2 with
  | some v => (preparePeriod base anti s).writeSize .q (s.regs.rsp + 8) v
  | none => preparePeriod base anti s

def PeriodResultExpected : Prop :=
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 40 ∧
      t.rip = statusAt base anti 19 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = (Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
