import Reference.QuicKeyUpdate
open Quic.KeyUpdate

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
    let rx := block (3*k+2) 48
    let next := block (255-k+42) 48
    for role in [0,1] do
      for phase in [0,1] do
        let r := reference ⟨role,phase,c,s,rx,next,hp⟩
        IO.println ("{" ++ String.intercalate "," [toString role.toNat,toString phase.toNat,
          toString r.phase.toNat,toString r.packetNumber.toNat ++ "ULL",toString r.sent.toNat,
          field c,field s,field rx,field next,field hp,field r.client,field r.server,
          field r.previous,field r.rx,field r.tx,field r.nextRx] ++ "},")
  IO.println "};"
