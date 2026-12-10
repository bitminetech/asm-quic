import Reference.QuicPut16

-- Fixed values from the big-endian representation and truncation rule.
#guard (Quic.Put16.reference 0).toList == [0, 0]
#guard (Quic.Put16.reference 1).toList == [0, 1]
#guard (Quic.Put16.reference 0x1234).toList == [0x12, 0x34]
#guard (Quic.Put16.reference 0x123456).toList == [0x34, 0x56]
#guard (Quic.Put16.reference 0xffffffffffffffff).toList == [0xff, 0xff]
