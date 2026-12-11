import Reference.QuicStreamHandle

open Quic.StreamHandle

private def generations : Array (BitVec 32) :=
  #[0, 1, 0xffff, 0x80000000, 0xffffffff]

private def matchesVectors : Bool := Id.run do
  let base : Nat := 1480 + 2520 * 3
  for index in [:1048576] do
    for generation in generations do
      let expected := (generation.zeroExtend 64 <<< (32 : Nat)) ||| BitVec.ofNat 64 index
      if run (BitVec.ofNat 64 base) (BitVec.ofNat 64 (base + 352 * index)) generation ≠
          (0, expected) then
        return false
  return true

#eval matchesVectors
