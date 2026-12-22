import EthLib.Cryptography.Hash.Sha256

private def lengths :=
  List.range 130 ++ [191,192,255,256,511,512,1023,1024,4095,4096] ++
    (List.range 73).map (7368 + ·)

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for n in lengths do
    for seed in [0, 173] do
      let bytes := ((List.range n).map fun i => UInt8.ofNat (i*37 + i/7 + seed)).toByteArray
      let digest := EthLib.Cryptography.Hash.Sha256.hash32 bytes
      let csv := String.intercalate "," (digest.toList.map (toString ·.toNat))
      IO.println ("{" ++ toString n ++ "," ++ toString seed ++ ",{" ++ csv ++ "}},")
  IO.println "};"
