import Reference.QuicHpMask

open Quic.HpMask

private def field (bytes : Vector UInt8 16) : String :=
  "{" ++ String.intercalate "," (bytes.toList.map (toString ·.toNat)) ++ "}"

private def emit (key sample : Vector UInt8 16) : IO Unit := do
  IO.println ("{" ++ String.intercalate "," [field key, field sample, field (block key sample)] ++ "},")

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  emit (Vector.replicate 16 0) (Vector.replicate 16 0)
  emit (Vector.replicate 16 255) (Vector.replicate 16 255)
  emit (Vector.ofFn fun i => UInt8.ofNat i.val) (Vector.ofFn fun i => UInt8.ofNat (17 * i.val))
  for seed in List.range 32 do
    let data := fun i : Nat => UInt8.ofNat ((seed+1)*(37*i + i*i) + 91*seed + 23*i)
    let key : Vector UInt8 16 := Vector.ofFn fun i => data i.val
    for offset in [0,8,16,24] do
      emit key (Vector.ofFn fun i => data (offset+i.val))
  IO.println "};"
