import Reference.QuicCertExts

open Quic.CertExts
open EthLib.Networking.Libp2p.Tls

private abbrev Bytes := List UInt8

private def tlv (tag : UInt8) (xs : Bytes) : Bytes :=
  let n := xs.length
  let len := if n < 128 then [UInt8.ofNat n] else if n < 256 then
    [0x81, UInt8.ofNat n] else [0x82, UInt8.ofNat (n/256), UInt8.ofNat n]
  tag :: len ++ xs

private def item (oid flag data : Bytes) :=
  tlv 48 (tlv 6 oid ++ flag ++ tlv 4 data)

private def samples : Array Bytes := Id.run do
  let host := libp2pOid.data.toList
  let yes := tlv 1 [255]
  let h := item host yes [7,8,9]
  let u := item [0x55,29,19] [] []
  let mut xs := #[[], [48], [48,0], [48,128], [48,129,0], tlv 48 u,
    tlv 48 (h ++ h), tlv 48 (u ++ h ++ u), tlv 48 (h ++ u ++ h),
    tlv 48 (item host [] []), tlv 48 (h ++ [0]), tlv 48 h ++ [0],
    tlv 48 (item host (tlv 1 []) []), tlv 48 (item host (tlv 1 [255,0]) []),
    tlv 48 (item host (yes ++ yes) []), tlv 48 (tlv 48 (tlv 6 host ++ tlv 4 [] ++ [0]))]
  for k in [:256] do
    let byte := UInt8.ofNat k
    let other := [0x55, 29, byte]
    xs := xs.push (tlv 48 (item host (tlv 1 [byte]) [1]))
    xs := xs.push (tlv 48 (item other yes [] ++ h))
    xs := xs.push (tlv 48 (h ++ item other [] []))
    xs := xs.push (tlv 48 (item [byte,1] [] [] ++ h))
    xs := xs.push (tlv 48 (item [0x81,byte] [] [] ++ h))
  for n in [0,1,2,3,6,10,63,106,107,108,109,110,111,112,113,121,122,123,124,125,126,127,128,129,
      236,237,238,239,240,241,242,243,244,245,246,247,253,254,255,256,257,512,1024,2019,2020,2021,2022] do
    xs := xs.push (tlv 48 (item host [] (List.replicate n 0x83)))
  let many := (List.range 240).flatMap fun i =>
    item [UInt8.ofNat (i/127 + 1), UInt8.ofNat (i%127)] [] []
  xs := xs.push (tlv 48 (many ++ h))
  xs := xs.push (tlv 48 (many ++ h ++ item [1,0] [] []))
  let input := tlv 48 (u ++ h)
  for i in [:input.length] do
    xs := xs.push (input.take i)
    for j in [:8] do
      xs := xs.push (input.set i (input[i]! ^^^ UInt8.ofNat (2^j)))
  return xs.filter (·.length ≤ 2048)

def main (args : List String) : IO Unit := do
  let mut total := 0
  let mut accepted := 0
  let mut rows := #[]
  for bytes in samples do
    let r := reference bytes.toByteArray
    if r.found then
      unless 0 < r.start ∧ r.start ≤ r.stop ∧ r.stop ≤ bytes.length do
        throw <| IO.userError "invalid extension bounds"
      accepted := accepted + 1
    else unless r.start = 0 ∧ r.stop = 0 do
      throw <| IO.userError "uncleared rejection"
    if !args.isEmpty then
      let fields := [bytes.length, r.found.toNat, r.start, r.stop] ++ bytes.map UInt8.toNat
      rows := rows.push (String.intercalate "," (fields.map toString) ++ ",")
    total := total + 1
  unless accepted > 100 ∧ total - accepted > 100 do
    throw <| IO.userError "insufficient coverage"
  if let some file := args.head? then
    IO.FS.writeFile file (String.intercalate "\n" rows.toList ++ "\n")
  IO.println s!"PASS {total} extension cases, {accepted} accepted"
