import Reference.QuicLayout

open Quic.Layout

def special : Array Nat :=
  #[0, 1, 2, 3, 15, 16, 31, 32, 191, 192, 193, 65535, 65536, 65537, 2^20, 2^20+1,
    2^23-1, 2^23, 2^40-1, 2^40, 2^40+1, 2^60-1, 2^60, 2^63, 2^64-1]

def configFixture (maximal : Bool) : Array Nat :=
  if maximal then
    #[192, 1, 2, 0, 0, 0, 0, 65535, 2^20, 2^40, 2^40-1, 2^40-1, 2^40-1,
      2^60-1, 2^60-1, 2^60-1, 2^64-1, 1, 65536, 0, 0, 0, 0, 2^23-1]
  else
    #[192, 1, 1, 0, 0, 0, 0, 1, 1, 65536, 0, 1, 0, 0, 0, 0, 1, 0, 16, 0, 0, 0, 0, 0]

def bytes (words : Array Nat) (i : Nat) : UInt8 :=
  (EthLib.Base.ByteOrder.toLE 8 words[i / 8]!).getD (i % 8) 0

def expected (words : Array Nat) (input output : Nat) : Outcome :=
  if output < 32 then .small
  else if input < 192 || words[0]! < 192 || words[1]! != 1 ||
      !(#[1, 2].contains words[2]!) ||
      words[7]! == 0 || words[7]! > 65535 ||
      words[8]! == 0 || words[8]! > 2^20 ||
      !((List.range 25).any fun i => words[9]! == 2^(i+16)) ||
      words[10]! ≥ 2^40 || words[11]! == 0 || words[11]! ≥ 2^40 || words[12]! ≥ 2^40 ||
      words[13]! ≥ 2^60 || words[14]! ≥ 2^60 || words[15]! ≥ 2^60 ||
      words[16]! == 0 || words[17]! > 1 || words[18]! < 16 || words[18]! > 65536 ||
      words[23]! ≥ 2^23 then .invalid
  else
    let stream := 1480 + 2520 * words[7]!
    let streamEnd := stream + 352 * words[8]!
    let padding := (64 - streamEnd % 64) % 64
    let heap := streamEnd + padding
    .layout ⟨heap + words[9]!, 1480, stream, heap⟩

def check (words : Array Nat) (input output : Nat) : IO Unit := do
  let want := expected words input output
  let got := evaluate input output (bytes words)
  if got != want then
    throw (IO.userError s!"config {words} extent ({input}, {output}): expected {repr want}, got {repr got}")
  if let .layout r := got then
    let expectedWords := #[r.stateSize, r.connectionOffset, r.streamOffset, r.heapOffset]
    for i in [:32] do
      let byte := UInt8.ofNat ((expectedWords[i / 8]! / 256^(i%8)) % 256)
      if resultByte r i != byte then
        throw (IO.userError s!"layout byte {i}: expected {byte}, got {resultByte r i}")

def main : IO Unit := do
  let mut count := 0
  for maximal in [false, true] do
    let fixture := configFixture maximal
    for i in [:24] do
      for word in special do
        check (fixture.set! i word) 192 32
        count := count + 1
    for input in [:193] do
      for output in [:33] do
        check fixture input output
        count := count + 1
  IO.println s!"PASS {count} independent QUIC layout vectors"
