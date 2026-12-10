namespace Quic.PTOPeriod

abbrev Word := BitVec 64

def granularity : Nat := 1000

/-- The repository bounds the exponential backoff at 16 doublings. -/
def maxBackoff : Nat := 16

/-- RFC 9002 §6.2.1, measured in integer microseconds. The Initial and
Handshake spaces exclude ACK delay. Compute the period before narrowing. -/
def duration (space smooth variance maxDelay count : Word) : Nat :=
  (smooth.toNat + max (4 * variance.toNat) granularity +
    (if space = 2 then maxDelay.toNat else 0)) * 2 ^ min count.toNat maxBackoff

/-- Status 2 covers unknown packet-number spaces and unrepresentable periods. -/
def period (space smooth variance maxDelay count : Word) : Word × Option Word :=
  let us := duration space smooth variance maxDelay count
  if space.toNat ≤ 2 ∧ us < 2 ^ 64 then
    (0, some (BitVec.ofNat 64 us))
  else
    (2, none)

end Quic.PTOPeriod
