import Reference.QuicHkdfExtract

open Quic.HkdfExtract

private def sample (k : Nat) : List UInt8 :=
  (List.range 32).map fun i =>
    if k == 0 then 0 else if k == 1 then 255 else
    if k < 258 then if i == (k-2)/8 then UInt8.ofNat (2^((k-2)%8)) else 0
    else UInt8.ofNat ((k+31)*i + i*i*37 + k/3 + 41)

private def array (xs : List UInt8) :=
  "{" ++ String.intercalate "," (xs.map (toString ·.toNat)) ++ "}"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for k in List.range 320 do
    let s := sample k
    let i := sample ((73*k+17)%320)
    for mode in List.range 4 do
      let salt := if mode % 2 = 0 then none else some s
      let ikm := if mode < 2 then none else some i
      let out := reference salt ikm
      if out.length != 32 then throw (IO.userError "invalid HKDF length")
      IO.println ("{" ++ String.intercalate "," [toString mode,array s,array i,array out] ++ "},")
  IO.println "};"
