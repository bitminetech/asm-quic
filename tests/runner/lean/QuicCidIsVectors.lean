import Reference.QuicCidIs

open Quic

private def length (index : Nat) : Nat :=
  if index < 26 then index else if index = 26 then 2^63 else 2^64 - 1

private def dataByte (index : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (index * 47 + 19)

private def fixture (flip offset : Nat) : Equal.ByteMemory := fun address =>
  if address.toNat < 32 then dataByte address.toNat
  else
    let index := address.toNat - 72
    dataByte (index + offset) ^^^ (if index = flip then 0x80 else 0)

def main : IO Unit := do
  let mut cases := 0
  for i in [0:28] do
    for j in [0:28] do
      let count := length i
      let size := length j
      for flip in [0:25] do
        for offset in [0:8] do
          let expected : BitVec 64 :=
            if count = size ∧ count ≤ 20 ∧ flip ≥ count then 1 else 0
          let p := if count = size ∧ 0 < count ∧ count ≤ 20 then BitVec.ofNat 64 offset else 0
          let actual := CidIs.reference (fixture flip offset) p 64 count size
          if actual != (0, expected) then
            throw (IO.userError s!"n={count} length={size} flip={flip} offset={offset}: {actual}")
          cases := cases + 1
  IO.println s!"{cases} connection ID reference vectors passed"
