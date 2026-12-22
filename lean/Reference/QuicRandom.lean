import EthLib.Cryptography.Hash.Sha256

namespace Quic.Random

abbrev Counter := BitVec 64

def little (c : Counter) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofBitVec (c.extractLsb' (8 * i) 8)

def block (key : List UInt8) (c : Counter) : List UInt8 :=
  (EthLib.Cryptography.Hash.Sha256.hash32 (key ++ little c).toByteArray).toList

/-- Emit exactly n bytes. Each call consumes its last partial block.
The stored counter is a little-endian word with modular increment. -/
def draw (key : List UInt8) (c : Counter) (n : Nat) : List UInt8 × Counter :=
  if n = 0 then ([],c)
  else
    let size := min 32 n
    let rest := draw key (c+1) (n-size)
    ((block key c).take size ++ rest.1,rest.2)
termination_by n
decreasing_by omega

end Quic.Random
