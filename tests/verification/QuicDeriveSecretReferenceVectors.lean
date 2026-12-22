import Reference.QuicDeriveSecret
open Quic.DeriveSecret

private def lengths :=
  List.range 130 ++ [191,192,255,256,511,512,1023,1024,4095,4096] ++
    (List.range 73).map (7368 + ·)

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (if bytes.isEmpty then ["0"] else bytes.map (toString ·.toNat)) ++ "}"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for n in lengths do
    for seed in [0,173] do
      let transcript := ((List.range n).map fun i => UInt8.ofNat (i*37 + i/7 + seed)).toByteArray
      let secret := (List.range 32).map fun i => UInt8.ofNat (seed + n*71 + i*i + 43*i)
      let label := if n < 4 then
          (["c hs traffic","s hs traffic","c ap traffic","s ap traffic"][n]!).toUTF8.toList
        else (List.range (n%33)).map fun i => UInt8.ofNat (seed + i*11 + n/4)
      let r := reference ⟨secret,label,transcript⟩
      IO.println ("{" ++ String.intercalate "," [toString n,toString seed,toString label.length,
        field secret,field label,field r.digest,field r.secret] ++ "},")
  IO.println "};"
