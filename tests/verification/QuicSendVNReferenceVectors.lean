import Reference.QuicSendVN

open Quic.SendVN

private def sample (n seed : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (i * (seed*2+1) + i/3 + 37*seed)

private def array (xs : List UInt8) : String :=
  if xs.isEmpty then "{0}" else "{" ++ String.intercalate "," (xs.map (toString ·.toNat)) ++ "}"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for d in List.range 21 do
    for s in List.range 21 do
      let seed := 21*d+s
      let count := 8 * (seed%5)
      let exactSize := 24 + count + actionSize d s
      for k in List.range 4 do
        let extent := [24+count,exactSize-1,exactSize,exactSize+16][k]!
        let counter : BitVec 64 := [0,255,-1,0x0123456789abcdef][k]!
        let x : Input := ⟨sample d (seed+1),sample s (seed+2),sample 40 seed,
          sample 32 (seed+k),counter,extent,count⟩
        let out := reference x
        let fields := [toString d,toString s,toString extent,toString count,toString out.count,
          array x.dcid,array x.scid,array x.route,array x.key,array (Quic.Random.little counter),
          array (Quic.Random.little out.counter),array out.appended]
        IO.println ("{" ++ String.intercalate "," fields ++ "},")
  IO.println "};"
