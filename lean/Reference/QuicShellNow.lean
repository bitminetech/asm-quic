import Init

namespace Quic.ShellNow

/-- Public readings returned by the synchronous Windows performance APIs. -/
structure Reading where
  ticks : BitVec 64
  frequency : BitVec 64

def micros (r : Reading) : Nat := r.ticks.toNat * 1000000 / r.frequency.toNat

structure Valid (r : Reading) : Prop where
  nonnegative : r.ticks.toNat < 2^63
  positive : 0 < r.frequency.toNat
  frequencyBound : r.frequency.toNat ≤ 18446744073709
  duration : micros r < 2^64

def result (r : Reading) := BitVec.ofNat 64 (micros r)

end Quic.ShellNow
