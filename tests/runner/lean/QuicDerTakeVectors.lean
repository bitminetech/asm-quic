import Reference.QuicDerTake

open Quic.DerTake

private def check (headBytes : List UInt8) (tag extent status start stop : Nat) : Bool :=
  let input : ByteArray := ⟨((headBytes ++ List.replicate (extent - headBytes.length) 0).take extent).toArray⟩
  let expected := if status = 0 then
    some (BitVec.ofNat 64 headBytes.head!.toNat, BitVec.ofNat 64 start, BitVec.ofNat 64 stop)
  else none
  outcome input (UInt64.ofNat tag) == (BitVec.ofNat 64 status, expected)

def main : IO Unit := do
  for pair in [0:65536] do
    let a := pair / 256
    let b := pair % 256
    let status := if a != 0 && a % 32 != 31 && b == 0 then 0 else 2
    unless check [UInt8.ofNat a, UInt8.ofNat b] a 2 status 2 2 do
      throw (IO.userError s!"reference byte pair {pair} failed")
  let vectors : List (List UInt8 × Nat × Nat × Nat × Nat) :=
    [([4, 0], 0, 2, 0, 0),
     ([4, 0], 1, 2, 0, 0),
     ([4, 0], 8, 0, 2, 2),
     ([0x20, 1], 3, 0, 2, 3),
     ([4, 0x7f], 128, 2, 0, 0),
     ([4, 0x7f], 129, 0, 2, 129),
     ([4, 0x80], 10, 2, 0, 0),
     ([4, 0x81, 0x7f], 131, 2, 0, 0),
     ([4, 0x81, 0x80], 2, 2, 0, 0),
     ([4, 0x81, 0x80], 130, 2, 0, 0),
     ([4, 0x81, 0x80], 131, 0, 3, 131),
     ([4, 0x81, 0xff], 258, 0, 3, 258),
     ([4, 0x82, 0, 0xff], 260, 2, 0, 0),
     ([4, 0x82, 1, 0], 3, 2, 0, 0),
     ([4, 0x82, 1, 0], 259, 2, 0, 0),
     ([4, 0x82, 1, 0], 260, 0, 4, 260),
     ([4, 0x82, 0xff, 0xff], 65538, 2, 0, 0),
     ([4, 0x82, 0xff, 0xff], 65539, 0, 4, 65539),
     ([4, 0x83, 1, 0, 0], 65541, 2, 0, 0),
     ([4, 0xff, 1, 1, 1], 65000, 2, 0, 0)]
  for (headBytes, extent, status, start, stop) in vectors do
    let tag := headBytes.head!.toNat
    for _ in [0:32] do
      unless check headBytes tag extent status start stop do
        throw (IO.userError s!"reference boundary {headBytes} with extent {extent} failed")
      unless check headBytes ((tag + 1) % 256) extent 2 0 0 do
        throw (IO.userError s!"reference mismatched tag for {headBytes} with extent {extent}")
      unless check headBytes (tag + 256) extent 2 0 0 do
        throw (IO.userError s!"reference wide tag for {headBytes} with extent {extent}")
  IO.println "PASS reference 67456 tagged DER vectors"
