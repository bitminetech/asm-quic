import Reference.QuicHeapAlloc

open Quic.HeapAlloc

private def asMemory (data : ByteArray) (base : Nat) : Bytes :=
  fun i => data[base + i]?.getD 0

/-- The fixture stores three little-endian u64s (extent, request, and expected
    result), the initial state, and the expected final state for each case. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a heap allocation vector file")
  let input ← IO.FS.readBinFile path
  let mut cursor := 0
  let mut count := 0
  while cursor < input.size do
    if cursor + 24 > input.size then
      throw (IO.userError s!"truncated vector header at case {count}")
    let header := asMemory input cursor
    let extent := readLE header 0 8
    let requested := readLE header 8 8
    let payload := readLE header 16 8
    if cursor + 24 + 2 * extent > input.size then
      throw (IO.userError s!"truncated vector memory at case {count}")
    let initial := asMemory input (cursor + 24)
    let final := asMemory input (cursor + 24 + extent)
    let expected := result initial requested
    if expected.payload ≠ payload then
      throw (IO.userError s!"payload mismatch at case {count}")
    let actual := expected.after initial
    for i in [0:extent] do
      if actual i ≠ final i then
        throw (IO.userError s!"state byte {i} differs in case {count}")
    cursor := cursor + 24 + 2 * extent
    count := count + 1
  if count = 0 then throw (IO.userError "expected at least one vector")
  IO.println s!"PASS reference payload and state bytes for {count} cases"
