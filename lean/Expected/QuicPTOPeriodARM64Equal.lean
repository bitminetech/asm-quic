import Expected.QuicPTOPeriodLinked
import Expected.QuicPTOPeriodARM64Invalid
import Expected.QuicPTOPeriodARM64Overflow

namespace Quic.PTOPeriod.ARM64

open Arm64

def invalidTrace (base : Word) (s : State) : List Event :=
  [(addr base 0, some (ptr s 1, 8), none), eventAt base 1, eventAt base 2, eventAt base 29, eventAt base 30]

def fullTrace (base : Word) (s : State) : List Event :=
  if 2 < (inputs s).space.toNat then invalidTrace base s
  else if (result (inputs s)).1 = 0 then successTrace base s
  else overflowTrace base s

def CoreExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (fullTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (fullTrace base s).length ≤ 29

def LinkedExpected (p : Linked.Profile) : Prop :=
  Linked.LoadPreserved p ∧ ∀ (call : Linked.Invocation p) s, Entry call.actualEntry s →
    ptr s 30 = call.continuation →
    ∃ t, Fetched (program call.actualEntry) s (fullTrace call.actualEntry s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ t.pc = call.continuation ∧ (fullTrace call.actualEntry s).length ≤ 29

end Quic.PTOPeriod.ARM64
