import Reference.QuicPut24

open Quic.Put24

-- Expected bytes are derived independently from the network-order encoding.
example : encode 0 = [0x00, 0x00, 0x00] := by rfl
example : encode 1 = [0x00, 0x00, 0x01] := by rfl
example : encode 0x123456 = [0x12, 0x34, 0x56] := by rfl
example : encode 0x1000000 = [0x00, 0x00, 0x00] := by rfl
example : encode 0xffffffffffffffff = [0xff, 0xff, 0xff] := by rfl

#print axioms Quic.Put24.encode_bytes
