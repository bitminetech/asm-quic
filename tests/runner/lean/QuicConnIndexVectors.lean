import Reference.QuicConnIndex

open Quic.ConnIndex

/-- The first slot, its successor, and the final slot of the largest
    documented table. Offsets come from ST_FIXED and C_SIZE. -/
def main : IO Unit := do
  let vectors : List (BitVec 64 × BitVec 64) :=
    [(1480, 0), (4000, 1), (165147160, 65534)]
  for (slot, expected) in vectors do
    let actual := result 1480 slot
    unless actual == expected do
      throw (IO.userError s!"offset {slot.toNat}: expected index {expected.toNat}, got {actual.toNat}")
  IO.println s!"PASS {vectors.length} quic_conn_index reference vectors"
