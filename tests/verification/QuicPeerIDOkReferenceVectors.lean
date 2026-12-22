import Reference.QuicPeerIDOk

open Quic.PeerIDOk

private def host (seed n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat <|
    match seed with
    | 0 => 0
    | 1 => 255
    | 2 => i
    | _ => i * 91 + i / 3 + 123

private def array (xs : List UInt8) : String :=
  "{" ++ (if xs.isEmpty then "0" else String.intercalate "," (xs.map (toString ·.toNat))) ++ "}"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for n in List.range 129 do
    for seed in List.range 4 do
      let key := host seed n
      let id := peerID key
      for expected in [id, [], id.dropLast, id ++ [0], List.replicate 48 0xff,
          id.set 0 (id[0]! ^^^ 1), id.set 1 (id[1]! ^^^ 1),
          id.set (id.length - 1) (id[id.length - 1]! ^^^ 1)] do
        let result := reference key expected
        IO.println ("{" ++ toString n ++ "," ++ toString expected.length ++ "," ++
          toString result.toNat ++ "," ++ array key ++ "," ++ array expected ++ "},")
  IO.println "};"
