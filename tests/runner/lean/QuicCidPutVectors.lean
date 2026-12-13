import Reference.QuicCidPut

open Quic.CidPut

private def runtimeExpected (n : Nat) (getByte : Nat → UInt8) (j : Nat) : UInt8 :=
  if j = 0 then UInt8.ofNat n
  else if j < 8 then 0
  else if j - 8 < n then getByte (j - 8)
  else 0

private def check (n : Nat) (getByte : Nat → UInt8) : Bool :=
  if h : n ≤ wireLimit then
    let (status, record) := reference ⟨n, h, Vector.ofFn fun i => getByte i.val⟩
    status == 0 && (List.range 32).all fun j => record.toArray[j]! == runtimeExpected n getByte j
  else false

def main : IO Unit := do
  for n in [:21] do
    for offset in [:8] do
      for seed in [:16] do
        let getByte := fun i => UInt8.ofNat ((i + 8 * offset) * 239 + seed * 61)
        unless check n getByte do
          throw <| IO.userError s!"aligned CID vector {n} {offset} {seed}"
    let rounded := ((n + 7) / 8) * 8
    let getByte := fun i => UInt8.ofNat ((24 - rounded + i) * 13)
    unless check n getByte do
      throw <| IO.userError s!"CID guard-page vector {n}"
  IO.println "PASS reference comparison for 2,688 aligned CID cases and 21 guard-page CID byte patterns"
