import Reference.QuicStreamRef

open Quic

private def kindValues : List (BitVec 64) :=
  (List.range 256).map (BitVec.ofNat 64) ++ [7, 8, 4, 0xfedcba9876543207]

private def generations : List (BitVec 32) :=
  [0, 65535, 65536, 0x89abcdef, 0xffffffff]

private def indices : List (BitVec 64) :=
  [0, 1048575, 0x100000000, 0x76543210fedcba98, 0xffffffffffffffff]

private def test (count : Nat) (kind : BitVec 64) (generation : BitVec 32)
    (slot poison : BitVec 64) : Bool := Id.run do
  let header := (kind &&& 255) ||| ((generation.zeroExtend 64 &&& 65535) <<< 16) ||| (slot <<< 32)
  let beforeWord := fun w =>
    if w == 6 then BitVec.ofNat 64 count
    else (0x2132435465768798 * BitVec.ofNat 64 (w + 1)) ^^^ poison
  let byte := fun w i => ((w : BitVec 64) >>> (8 * (i % 8))).setWidth 8
  let before := fun i => byte (beforeWord (i / 8)) i
  for i in [:160] do
    let word := i / 8
    let expected := if word == 6 then BitVec.ofNat 64 (count + 1)
      else if word == 8 + count * 2 then header
      else if word == 9 + count * 2 then 0
      else beforeWord word
    if StreamRef.packetByte before count kind generation slot i != byte expected i then
      return false
  return true

def main : IO Unit := do
  let mut checked := 0
  for count in [:6] do
    for kind in kindValues do
      for generation in generations do
        for slot in indices do
          for poison in ([0, 0xffffffffffffffff] : List (BitVec 64)) do
            unless test count kind generation slot poison do
              throw (IO.userError s!"stream reference mismatch at {count}, {kind}, {generation}, {slot}, {poison}")
            checked := checked + 1
  IO.println s!"PASS {checked} stream reference packet vectors"
