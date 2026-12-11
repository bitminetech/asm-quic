import Reference.QuicPTOPeriodUncapped

namespace Quic.PhaseStart

abbrev Word := BitVec 64

def lastFinite : Nat := 2 ^ 64 - 2

/-- RFC 9001 §6.5, RFC 9002 §6.2.1, and the connection's finite timestamp ceiling. -/
def deadline (now smooth variance maxDelay count : Word) : Word :=
  BitVec.ofNat 64 (min lastFinite
    (now.toNat + 3 * PTOPeriodUncapped.duration 2 smooth variance maxDelay count))

structure Update where
  phaseFirst : Word
  previousUntil : Word
  deriving DecidableEq

def reference (nextPN now smooth variance maxDelay count : Word) : Word × Update :=
  (0, ⟨nextPN, deadline now smooth variance maxDelay count⟩)

end Quic.PhaseStart
