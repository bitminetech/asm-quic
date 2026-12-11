import Reference.QuicCidIs
import Expected.QuicBytesIsReference

namespace Quic.CidIs

def Matches (memory : Equal.ByteMemory) (p cid : Equal.Address) (count length : Nat) : Prop :=
  count = length ∧ count ≤ CidPut.wireLimit ∧
    Equal.matched memory p (Equal.address cid payloadOffset) count

def ReferenceExpected : Prop :=
  ∀ memory p cid count length,
    (reference memory p cid count length).1 = 0 ∧
    ((reference memory p cid count length).2 = 1 ↔ Matches memory p cid count length) ∧
    ((reference memory p cid count length).2 = 0 ↔ ¬ Matches memory p cid count length)

end Quic.CidIs
