import Reference.QuicRandom

private def sample (seed : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat <|
    match seed with
    | 0 => 0
    | 1 => 255
    | 2 => i
    | 3 => 255 - i
    | _ => i * (2 * seed + 1) + i / 3 + 37 * seed

private def array (xs : List UInt8) : String :=
  "{" ++ String.intercalate "," (xs.map (toString ·.toNat)) ++ "}"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for seed in [0,1,2,17] do
    for c in ([0,255,4294967295,0x0123456789abcdef,0xfffffffffffffffe,0xffffffffffffffff] :
        List Quic.Random.Counter) do
      for n in (List.range 68 ++ [95,96,97,127,128,129,255,256,257] : List Nat) do
        let key := sample seed
        let (bytes,next) := Quic.Random.draw key c n
        let out := if n = 0 then "{0}" else array bytes
        IO.println ("{" ++ toString n ++ "," ++ array key ++ "," ++
          array (Quic.Random.little c) ++ "," ++ array (Quic.Random.little next) ++ "," ++ out ++ "},")
  IO.println "};"
