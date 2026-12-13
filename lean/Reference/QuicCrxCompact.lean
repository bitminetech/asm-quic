import Std

namespace Quic.Reference.CrxCompact

/-- RFC 9000 §19.6 bounds the absolute end of a CRYPTO interval. -/
def maxCryptoOffset : Nat := 2 ^ 62 - 1

/-- Payload extent of an allocated CRYPTO receive block, excluding its heap header. -/
def capacity : Nat := 4080

structure Range where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure State where
  base : Nat
  taken : Nat
  ranges : List Range
  block : Nat → UInt8

def endOf (ranges : List Range) : Nat :=
  (ranges.getLast?.map Range.stop).getD 0

def separated : List Range → Bool
  | [] | [_] => true
  | a :: b :: rest => a.stop < b.start && separated (b :: rest)

def contiguousPrefix (s : State) : Bool :=
  s.taken == 0 || (s.ranges.head?.any fun r => r.start == 0 && s.taken ≤ r.stop)

/-- The range list stores offsets relative to the current receive block.
    Adjacent intervals are already merged by the receive-side range insertion. -/
def valid (s : State) : Bool :=
  s.ranges.length ≤ 4 && s.ranges.all (fun r => r.start < r.stop) &&
  separated s.ranges && contiguousPrefix s && s.base + endOf s.ranges ≤ maxCryptoOffset

def status (s : State) : Nat :=
  if !valid s then 2 else if capacity < endOf s.ranges then 1 else 0

def shifted (taken : Nat) (r : Range) : Range :=
  ⟨r.start - taken, r.stop - taken⟩

def compact (s : State) : Nat × State :=
  let code := status s
  if code ≠ 0 || s.taken == 0 then (code, s)
  else
    let suffix := (s.ranges.map (shifted s.taken)).filter fun r => r.start < r.stop
    (0, {
      base := s.base + s.taken
      taken := 0
      ranges := suffix
      block := fun i =>
        if i < endOf s.ranges - s.taken then s.block (i + s.taken) else s.block i })

end Quic.Reference.CrxCompact
