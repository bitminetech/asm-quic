import Reference.QuicBytesIs
import Reference.QuicCidPut

namespace Quic.CidIs

/-- Offset of the wire bytes in the fixed-width ConnectionId record. -/
def payloadOffset : Nat := 8

/-- Both lengths are decoded u64 input words. Invalid wire lengths are mismatches. -/
def reference (memory : Equal.ByteMemory) (p cid : Equal.Address)
    (count length : Nat) : BitVec 64 × BitVec 64 :=
  if count ≤ CidPut.wireLimit ∧ length ≤ CidPut.wireLimit then
    BytesIs.reference memory p (Equal.address cid payloadOffset) count length
  else
    (0, 0)

end Quic.CidIs
