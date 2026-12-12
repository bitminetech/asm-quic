import Reference.QuicConnFind

open Quic.ConnFind

private def cid (word : BitVec 64) : ConnectionId :=
  EthLib.Base.ByteOrder.toLE 8 word.toNat

private def check (index : Nat) (length : BitVec 64) (mode : Nat) : IO Unit := do
  let wire : BitVec 64 := 0x89abcdef12340000 ||| BitVec.ofNat 64 index
  let stored := if mode ≥ 3 then wire ^^^ (1 <<< (8 * (mode - 1))) else wire
  let slot : Slot :=
    ⟨if mode = 1 then 0 else 1, cid stored, if mode = 2 then 5 else 1⟩
  let result := Quic.ConnFind.result 1480 65535 (fun _ => slot) length (cid wire)
  let expect := if index < 65535 && mode == 0 && length == 8
    then BitVec.ofNat 64 (1480 + 2520 * index) else 0
  unless result == (0, expect) do
    throw (IO.userError s!"index {index}, length {length}, mode {mode}: expected (0, {expect}), got {result}")

def main : IO Unit := do
  for index in [:65536] do
    for mode in [:9] do
      check index 8 mode
  for length in ([0, 7, 9, -1] : List (BitVec 64)) do
    for index in [:2] do
      check index length 0
  IO.println "PASS 589832 quic_conn_find reference vectors"
