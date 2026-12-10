import Reference.QuicPTOPeriod

namespace Quic.CloseTimer

abbrev Word := BitVec 64

def lastFinite : Nat := 2 ^ 64 - 2

/-- RFC 9000 §10.2 with the repository's finite timestamp ceiling. The
Application Data PTO is computed after resetting the backoff count. -/
def deadline (now smooth variance maxDelay : Word) : Word :=
  BitVec.ofNat 64 (min lastFinite
    (now.toNat + 3 * PTOPeriod.duration 2 smooth variance maxDelay 0))

structure Update where
  count : Word
  closeAt : Word
  lossAt : Word
  pingAt : Word

def reference (now smooth variance maxDelay : Word) : Word × Update :=
  (0, ⟨0, deadline now smooth variance maxDelay, -1, -1⟩)

end Quic.CloseTimer
