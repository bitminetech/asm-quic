import Reference.QuicConnAt

open Quic.ConnAt

def main : IO Unit := do
  let vectors : List (BitVec 64 × BitVec 64) :=
    [(0, 1480), (1, 4000), (32767, 82574320), (65534, 165147160)]
  for (index, expected) in vectors do
    let actual := result 1480 index
    unless actual == expected do
      throw (IO.userError s!"index {index.toNat}: expected offset {expected.toNat}, got {actual.toNat}")
  IO.println s!"PASS {vectors.length} ConnAt reference vectors"
