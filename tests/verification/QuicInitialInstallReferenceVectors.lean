import Reference.QuicInitialInstall
open Quic.InitialInstall

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (if bytes.isEmpty then ["0"] else bytes.map (toString ·.toNat)) ++ "}"

private def emit (dcid : List UInt8) : IO Unit := do
  for role in [(0 : BitVec 64),1] do
    let flags : BitVec 64 := BitVec.ofNat 64 (0xcad937aefaac1248 + dcid.length + role.toNat)
    let r := reference ⟨role,dcid,flags⟩
    IO.println ("{" ++ String.intercalate "," [toString dcid.length, toString role.toNat,
      toString flags.toNat ++ "ULL", toString r.flags.toNat ++ "ULL", field dcid, field r.keys] ++ "},")

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  emit [0x83,0x94,0xc8,0xf0,0x3e,0x51,0x57,0x08]
  emit []
  for n in List.range 20 do
    for seed in List.range 32 do
      emit ((List.range (n+1)).map fun i => UInt8.ofNat (i*i + (seed+1)*i*17 + seed*71 + n*13))
  IO.println "};"
