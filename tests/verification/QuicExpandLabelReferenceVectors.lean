import Reference.QuicExpandLabel
open Quic.ExpandLabel

private def data (k n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (k * 173 + (k+91)*i + i*i*47 + k/7 + 53)

private def field (xs : List UInt8) : String :=
  "{" ++ String.intercalate "," (if xs.isEmpty then ["0"] else xs.map (toString ·.toNat)) ++ "}"

def emit (x : Input) : IO Unit := do
  let out := reference x
  if out.length != x.length then throw (IO.userError "wrong result length")
  IO.println ("{" ++ String.intercalate "," [toString x.label.length, toString x.context.length,
    toString x.length,field x.secret,field x.label,field x.context,field out] ++ "},")

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for d in List.range 33 do
    for c in List.range 33 do
      let k := 33*d+c
      emit ⟨data k 32, data (3*k+2) d, data (7*k+9) c,(k*37)%65⟩
  for n in List.range 65 do
    for d in [0,1,7,8,31,32] do
      for c in [0,1,7,8,31,32] do
        emit ⟨data (n+5) 32,data (d+13) d,data (c+67) c,n⟩
  IO.println "};"
