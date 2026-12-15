import Reference.QuicStreamLost

open Quic.StreamLost
open Quic.RangesAdd (ByteMemory)

private def memory (ws : Array Nat) : ByteMemory :=
  fun i => UInt8.ofNat (ws[i/8]! >>> (8 * (i%8)))

private def check (origin flags pos : Nat) : IO Unit := do
  let start := #[0,2,0,5,50,12,26,15][pos]!
  let stop := #[4,6,0,8,55,13,28,20][pos]!
  let fin := (flags >>> 2) &&& 1
  let mut words := (Array.range 44).map (0x2734123481119000 + ·)
  let initial := 0x4000000000000002 + (flags%2)*2048 + (flags/8)*128
  words := words.set! 6 initial
  words := words.set! 14 (origin+4)
  words := words.set! 25 (5 + ((flags/2)%2)*2^63)
  let count := 0x554433221100ff00
  words := words.set! 16 (count + if pos ≥ 4 then 4 else 0)
  if pos ≥ 4 then
    for i in [0:4] do
      words := (words.set! (17+2*i) (origin+10+10*i)).set! (18+2*i) (origin+15+10*i)
  words := words ++ #[origin+start,origin+stop,fin]
  let mut out := words
  if flags%2 == 0 then
    if flags%8 == 4 then out := out.set! 6 (initial ||| 128)
    if pos == 1 || pos == 3 then
      out := ((out.set! 16 (count+1)).set! 17 (origin + if pos == 1 then 4 else 5)).set! 18 (origin+stop)
    else if pos == 4 then out := out.set! 24 (origin+55)
    else if pos == 6 then
      out := ((out.set! 16 (count+3)).set! 21 (origin+26)).set! 22 (origin+45)
    else if pos == 7 then
      out := (out.set! 16 (count+3)).set! 18 (origin+25)
      for i in [19:23] do out := out.set! i words[i+2]!
  let (status,after) := reference (memory words) 0 352
  unless status == 0 do throw <| IO.userError "wrong stream loss status"
  for i in [0:376] do
    unless after i == memory out i do
      throw <| IO.userError s!"mismatch at {i}, origin {origin}, flags {flags}, position {pos}"

def main : IO Unit := do
  for origin in [0,2^63-16,2^63,2^64-56] do
    for flags in [0:16] do
      for pos in [0:8] do check origin flags pos
  IO.println "PASS 512 stream loss reference vectors"
