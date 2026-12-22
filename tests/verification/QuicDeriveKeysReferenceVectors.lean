import Reference.QuicDeriveKeys
open Quic.DeriveKeys

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

private def secrets : List (List UInt8) :=
  let constant := (List.range 256).map fun n => List.replicate 32 (UInt8.ofNat n)
  let varied := (List.range 256).map fun n => (List.range 32).map fun i =>
    UInt8.ofNat (n + (17+n)*i + 137*i*i + i/5)
  let single := (List.range 256).map fun n => (List.range 32).map fun i =>
    UInt8.ofNat (if i = n/8 then 2^(n%8) else 0)
  constant ++ varied ++ single

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for s in secrets do
    IO.println ("{" ++ field s ++ "," ++ field (reference s) ++ "},")
  IO.println "};"
