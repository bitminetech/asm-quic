import Reference.QuicStreamAt

open Quic.StreamAt

def main : IO Unit := do
  let vectors : List (BitVec 64 × BitVec 64) :=
    [(0, 4000), (1, 4352), (524288, 184553376), (1048575, 369102400)]
  for (index, expected) in vectors do
    let actual := result 4000 index
    unless actual == expected do
      throw (IO.userError s!"index {index.toNat}: expected offset {expected.toNat}, got {actual.toNat}")
  IO.println s!"PASS {vectors.length} StreamAt reference vectors"
