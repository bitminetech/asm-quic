import Reference.QuicInstallKeys
open Quic.InstallKeys

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

private def block (k : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (k + (17+k)*i + 137*i*i + i/5)

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for k in List.range 128 do
    let c := if k = 0 then List.replicate 32 0 else block k
    let s := if k % 8 = 0 then c else block (k+128)
    let flags := BitVec.ofNat 64 (if k = 0 then 0 else if k = 1 then 2^64-1 else k*0x9e3779b97f4a7c15)
    for role in [0,1] do
      for space in [Quic.Space.PacketNumberSpace.initial,.handshake,.applicationData] do
        let r := reference ⟨space, role, c, s, flags⟩
        IO.println ("{" ++ toString space.index ++ "," ++ toString role.toNat ++ "," ++
          toString r.spaceOffset ++ "," ++ toString flags.toNat ++ "ULL," ++ toString r.flags.toNat ++
          "ULL," ++ field c ++ "," ++ field s ++ "," ++ field r.keys ++ "},")
  IO.println "};"
