import Reference.QuicStreamIndex

open Quic.StreamIndex

/-- The first two stream slots after one connection, and the last slot of
    the largest stream table. The pinned table starts at byte 4000. -/
def main : IO Unit := do
  let vectors : List (BitVec 64 × BitVec 64) :=
    [(4000, 0), (4352, 1), (369102400, 1048575)]
  for (slot, expected) in vectors do
    let actual := result 4000 slot
    unless actual == expected do
      throw (IO.userError s!"slot {slot.toNat} gave {actual.toNat}, expected {expected.toNat}")
  IO.println s!"PASS {vectors.length} quic_stream_index reference vectors"
