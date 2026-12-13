import Reference.QuicDerIntPut

namespace Quic.DerIntGet

/-- Portable result. A zero next offset records protocol rejection. -/
structure Result where
  next : Nat
  magnitude : Option (List UInt8)
  deriving Repr, DecidableEq

/-- Interpret the first single-octet-length INTEGER in the supplied suffix.
Reject zero as an ECDSA scalar. Keep the sign octet as padding when it fits, and drop it at width 33. -/
def parse (suffix : List UInt8) : Option (Nat × List UInt8) := do
  let tag :: len :: rest := suffix | none
  let n := len.toNat
  let contents := rest.take n
  let lead :: tail := contents | none
  if tag ≠ 2 ∨ rest.length < n ∨ 33 < n ∨ 128 ≤ lead.toNat then none
  else if lead = 0 then
    match tail with
    | [] => none
    | b :: _ =>
      if b.toNat < 128 then none
      else some (n + 2, List.replicate (33 - n) 0 ++ tail)
  else if 32 < n then none
  else some (n + 2, List.replicate (32 - n) 0 ++ contents)

/-- Only the extent fields are inspected on a sizing failure. Rejection
publishes the next-word discriminant and leaves the magnitude untouched. -/
def reference (input : List UInt8) (count start nextCapacity magnitudeCapacity : Nat) :
    Nat × Option Result :=
  if nextCapacity < 8 ∨ magnitudeCapacity < 32 then (1, none)
  else
    match parse ((input.take count).drop start) with
    | none => (0, some ⟨0, none⟩)
    | some (used, magnitude) => (0, some ⟨start + used, some magnitude⟩)

end Quic.DerIntGet
