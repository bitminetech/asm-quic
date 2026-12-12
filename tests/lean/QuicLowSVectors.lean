import Reference.QuicLowS

open Quic.LowS

private def order : Nat :=
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

private def encode (v : Nat) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofNat (v >>> (8 * (31 - i.val)))

private def boundaries : List (Vector UInt8 32) :=
  [0, 1, order / 2 - 1, order / 2, order / 2 + 1,
    order - 1, order, order + 1, 2 ^ 256 - 1].map encode

private def check (input : Vector UInt8 32) : IO Unit := do
  let v := input.toArray.foldl (fun acc b => (acc <<< 8) + b.toNat) (0 : Nat)
  let expect : BitVec 64 × Vector UInt8 32 :=
    if v = 0 || order ≤ v then (2, input)
    else if order / 2 < v then (0, encode (order - v))
    else (0, input)
  let actual := reference input
  unless expect.1 == actual.1 && expect.2.toArray == actual.2.toArray do
    throw (IO.userError s!"quic_low_s reference mismatch at {v}")

def main : IO Unit := do
  for input in boundaries do check input
  for input in boundaries do
    for i in List.finRange 32 do
      for j in [0:256] do
        check (input.set i (UInt8.ofNat j))
  let mut x : UInt64 := 0x932af43671
  for _ in [0:65536] do
    let mut input := Vector.replicate 32 (0 : UInt8)
    for i in List.finRange 32 do
      x := x ^^^ (x <<< 13)
      x := x ^^^ (x >>> 7)
      x := x ^^^ (x <<< 17)
      input := input.set i (UInt8.ofNat (x >>> 56).toNat)
    check input
  IO.println "PASS quic_low_s ETHLIB reference vectors (139273 cases)"
