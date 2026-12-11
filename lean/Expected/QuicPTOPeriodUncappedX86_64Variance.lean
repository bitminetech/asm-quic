import Models.QuicPTOPeriodUncappedX86_64Full

namespace Quic.PTOPeriodUncapped.X86_64
open X86

def varianceTrace (base : Word) (s : Cpu) : List Event :=
  [(address base 0, some (s.regs.rsi, 8), none), (address base 3, none, none),
   (address base 7, none, none), (address base 9, some (s.regs.rdi + varianceOffset, 8), none),
   (address base 16, none, none), (address base 19, none, none), (address base 23, none, none),
   (address base 102, none, none), (address base 107, some (s.regs.rsp, 8), none)]

/-- Exact fetched rejection when four times the variance overflows in a valid space. -/
def ExpectedVariance : Prop :=
  ∀ base s readable writable executable, Entry base s readable writable executable →
    (∀ i, i < 8 → readable (s.regs.rdi + varianceOffset + BitVec.ofNat 64 i)) →
    canonical (s.regs.rdi + varianceOffset) = true →
    (inputs s).space.toNat ≤ 2 → (inputs s).variance >>> (62 : Nat) ≠ 0 →
      ∃ t, FetchedFull base s (varianceTrace base s) t ∧ t.mem = referenceMemory s ∧
        NormalReturn s t ∧ (varianceTrace base s).length = 9

end Quic.PTOPeriodUncapped.X86_64
