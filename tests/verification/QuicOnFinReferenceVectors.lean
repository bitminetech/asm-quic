import Reference.QuicOnFin
open Quic.OnFin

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
      let x : Input := ⟨secret,transcript⟩
      let mac := (Quic.FinishedMac.reference x).mac
      let i := (seed+n) % 32
      let bad := mac.set i (mac[i]! ^^^ 1)
      let codes := [reference x mac,reference x bad,reference x [],reference x (mac.take 31),
        reference x (mac ++ [0]),reference x (mac ++ mac)]
      IO.println ("{" ++ String.intercalate "," [toString n,toString seed,
        field secret,field mac,field bad,"{" ++ String.intercalate "," (codes.map toString) ++ "}"] ++ "},")
  IO.println "};"
