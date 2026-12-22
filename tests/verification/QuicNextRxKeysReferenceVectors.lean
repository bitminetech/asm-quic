import Reference.QuicNextRxKeys
open Quic.NextRxKeys

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

private def block (k n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (k + (17+k)*i + 137*i*i + i/5)

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for k in List.range 256 do
    let c := if k = 0 then List.replicate 32 0 else block k 32
    let s := if k % 8 = 0 then c else block (k+128) 32
    let hp := block (255-k) 16
    for role in [0,1] do
      let r := reference ⟨role,c,s,hp⟩
      IO.println ("{" ++ toString role.toNat ++ "," ++ field c ++ "," ++ field s ++ "," ++
        field hp ++ "," ++ field r ++ "},")
  IO.println "};"
