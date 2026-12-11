import Reference.QuicFrameAck

open Quic.FrameAck

private def byte (n : Nat) : UInt8 := UInt8.ofNat n

private def encode (value width : Nat) : List UInt8 :=
  (List.range width).map fun i =>
    let tag := if i = 0 then (if width = 1 then 0 else if width = 2 then 64
      else if width = 4 then 128 else 192) else 0
    byte (tag + value / 256^(width - i - 1) % 256)

private def fragmentedWire (pairs width encoded : Nat) : List UInt8 :=
  encode (2 * (pairs - 1)) 2 ++ encode encoded width ++ encode (pairs - 1) 2 ++
    List.replicate (1 + 2 * (pairs - 1)) 0

private def fragmentedRanges (pairs : Nat) : List Range :=
  (List.range pairs).reverse.map fun i => ⟨2*i, 2*i⟩

private def ecn : List UInt8 := [3, 0, 1, 0, 0, 1, 1, 0x40, 2, 0x80, 0, 0, 3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
example :
    reference (fragmentedWire 65 8 (2^44)) 2 false 129 20 =
      .ack 141 ⟨2, wordMax, fragmentedRanges 65⟩ ∧
    reference (fragmentedWire 65 8 (2^44 - 1)) 2 false 129 20 =
      .ack 141 ⟨2, 2^64 - 2^20, fragmentedRanges 65⟩ ∧
    reference (fragmentedWire 750 1 1) 2 false 1499 20 =
      .ack 1504 ⟨2, 2^20, fragmentedRanges 750⟩ ∧
    reference [1, 0, 0] 2 false 1 0 = .protocolViolation 3 ∧
    reference [0, 0, 0, 1] 2 false 1 0 = .frameEncoding 4 ∧
    reference [1, 0, 1, 0, 0, 0] 2 false 2 0 = .frameEncoding 6 ∧
    (List.range ecn.length).all (fun i => reference (ecn.take i) 2 true 4 0 == .truncated) = true ∧
    reference (ecn ++ [42]) 2 true 4 0 =
      .ack 13 ⟨2, 0, [⟨3, 3⟩, ⟨0, 1⟩]⟩ := by
  decide +kernel
