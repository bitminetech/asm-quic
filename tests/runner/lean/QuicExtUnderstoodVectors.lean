import Reference.QuicExtUnderstood

open Quic.ExtUnderstood

private def threeBytes (x : Nat) : Bool :=
  let bytes := [UInt8.ofNat (x / 65536), UInt8.ofNat (x / 256), UInt8.ofNat x]
  let expected := [0x551d0e, 0x551d0f, 0x551d11, 0x551d13, 0x551d23, 0x551d25].contains x
  reference bytes == (0, if expected then 1 else 0)

private def lengths : Bool :=
  (List.range 17).all fun n =>
    let bytes := (([0x55, 0x1d, 0x0e] : List UInt8) ++ List.replicate 13 0).take n
    reference bytes == (0, if n = 3 then 1 else 0)

def main : IO Unit := do
  let correctPrefix := (List.range 256).all fun suffix => threeBytes (0x551d00 + suffix)
  let badPrefix := [0x001d0e, 0x541d0e, 0x561d0e, 0x551c0e, 0x551e0e, 0xff1d0e].all threeBytes
  if correctPrefix && badPrefix && lengths then
    IO.println "quic_ext_understood reference: 256 suffixes, 6 wrong prefixes, 17 lengths"
  else
    throw (IO.userError "quic_ext_understood reference vector mismatch")
