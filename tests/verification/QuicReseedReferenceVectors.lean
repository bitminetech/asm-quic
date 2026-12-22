import Reference.QuicReseed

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
  for a in List.range 24 do
    for b in List.range 24 do
      let key := sample a
      let entropy := sample b
      IO.println ("{" ++ array key ++ "," ++ array entropy ++ "," ++
        array (Quic.Reseed.update key entropy) ++ "},")
  IO.println "};"
