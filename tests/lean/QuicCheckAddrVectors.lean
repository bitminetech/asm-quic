import Reference.QuicCheckAddr

open Quic.CheckAddr

#guard word 4 0 == 1
#guard word 6 443 == 1
#guard word 4 65535 == 1
#guard word 6 65535 == 1
#guard word 4 65536 == 0
#guard word 6 65536 == 0
#guard word 6 0xffffffffffffffff == 0
#guard word 4 0x8000000000000000 == 0
#guard word 0 0 == 0
#guard word 2 65535 == 0
#guard word 5 443 == 0
#guard word 0x100000004 443 == 0
#guard word 0xffffffffffffffff 0xffffffffffffffff == 0
