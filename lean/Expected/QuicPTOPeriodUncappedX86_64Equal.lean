import Expected.QuicPTOPeriodUncappedLinked
import Expected.QuicPTOPeriodUncappedX86_64Invalid
import Expected.QuicPTOPeriodUncappedX86_64Variance
import Expected.QuicPTOPeriodUncappedX86_64Remaining

namespace Quic.PTOPeriodUncapped.X86_64

open X86

def fullTrace (base : Word) (s : Cpu) : List Event :=
  if 2 < (inputs s).space.toNat then invalidTrace base s
  else if (inputs s).variance >>> (62 : Nat) ≠ 0 then varianceTrace base s
  else remainingTrace base s

def CoreExpected : Prop :=
  ∀ base s readable writable executable, Entry base s readable writable executable → PeriodIO s readable →
    ∃ t, FetchedFull base s (fullTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (fullTrace base s).length ≤ 30

def LinkedExpected (p : Linked.Profile) : Prop :=
  Linked.LoadPreserved p ∧ ∀ (call : Linked.Invocation p) s r w x, Entry call.actualEntry s r w x →
    PeriodIO s r → s.mem.readSize .q s.regs.rsp = call.continuation →
    ∃ t, FetchedFull call.actualEntry s (fullTrace call.actualEntry s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ t.rip = call.continuation ∧ (fullTrace call.actualEntry s).length ≤ 30

end Quic.PTOPeriodUncapped.X86_64
