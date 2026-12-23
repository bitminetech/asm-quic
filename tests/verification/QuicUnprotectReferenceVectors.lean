import Reference.QuicUnprotect

open Quic.Unprotect

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

private def emit (seed offset total : Nat) : IO Unit := do
  let key : Block := Vector.ofFn fun i => UInt8.ofNat (seed * 71 + 31 * i.val)
  let packet : PacketBytes := fun i => UInt8.ofNat (seed * 137 + 13 * i + seed * i * i)
  let (status, output) := result key packet offset total
  let positions := List.range 64
  let scratch := if status != 0 then List.replicate 32 (0 : UInt8) else
    let mask := Quic.HpMask.block key (sample packet offset)
    let size := (width (packet 0) mask[0]).val + 1
    let win := (List.range 4).map fun i =>
      packet (offset + i) ^^^ (if i < size then mask[i+1]! else 0)
    [output 0] ++ win ++ [0,0,0,UInt8.ofNat size] ++ List.replicate 7 0 ++ mask.toList
  IO.println ("{" ++ String.intercalate "," [toString offset ++ "ULL",toString total,
    toString status,field key.toList,field (positions.map packet),field (positions.map output),field scratch] ++ "},")

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for seed in List.range 12 do
    for offset in [0,1,2,3,4,7,8,13,16,31] do
      for len in [19,20,21,32] do
        emit seed offset (offset + len)
    for offset in [0,2^64-20,2^64-1] do
      for total in [0,1,19,20,64] do emit seed offset total
  IO.println "};"
