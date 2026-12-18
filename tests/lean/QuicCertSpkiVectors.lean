import Requirements.QuicCertSpki

open Quic.CertSpki

private def check (xs : List UInt8) (kind : BitVec 64) : IO Unit := do
  unless reference xs == (0,kind) do
    throw <| IO.userError s!"SPKI classification failed for {xs}"

private def variations (prefixBytes : List UInt8) (n : Nat) (kind : BitVec 64) : IO Unit := do
  let data := prefixBytes ++ ((List.range (104 - prefixBytes.length)).map
    (fun i => UInt8.ofNat ((i + prefixBytes.length) * 19 + 3)))
  for len in [:105] do
    check (data.take len) (if len = n then kind else 0)
  let input := data.take n
  for i in [:n] do
    for mask in [1:256] do
      check (input.set i (input[i]! ^^^ UInt8.ofNat mask)) (if i < prefixBytes.length then 0 else kind)

def main : IO Unit := do
  variations p256Content 89 1
  variations edContent 42 2
  IO.println "PASS 33615 SPKI reference cases"
