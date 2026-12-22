import Reference.QuicHandshakeKeys
open Quic.HandshakeKeys

private def lengths :=
  List.range 130 ++ [191,192,255,256,511,512,1023,1024,4095,4096] ++
    (List.range 73).map (7368 + ·)

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

def main : IO Unit := do
  unless emptyHash == Quic.MessageHash.hashed ByteArray.empty do
    throw (IO.userError "empty transcript digest mismatch")
  let early := Quic.HkdfExtract.reference none none
  unless salt == Quic.ExpandLabel.reference ⟨early,derivedLabel,emptyHash,32⟩ do
    throw (IO.userError "no-PSK derived salt mismatch")
  IO.println "static const struct sample vectors[] = {"
  for n in lengths do
    for role in [0,1] do
      let seed := (n*71+173*role) % 256
      let flags := BitVec.ofNat 64 (if n = 0 then role*(2^64-1) else (n+role)*0x9e3779b97f4a7c15)
      let transcript := ((List.range n).map fun i => UInt8.ofNat (i*37 + i/7 + seed)).toByteArray
      let shared := (List.range 32).map fun i => UInt8.ofNat (seed + i*i + 43*i)
      let r := reference ⟨BitVec.ofNat 64 role,flags,shared,transcript⟩
      IO.println ("{" ++ String.intercalate "," [toString n,toString seed,toString role,
        toString flags.toNat ++ "ULL",toString r.flags.toNat ++ "ULL",
        field shared,field r.secret,field r.digest,field r.client,field r.server,field r.keys,field r.master] ++ "},")
  IO.println "};"
