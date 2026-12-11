import Reference.QuicBytesIs
import Expected.QuicEqualReference

namespace Quic.BytesIs

def ReferenceExpected : Prop :=
  ∀ memory p q n m, (reference memory p q n m).1 = 0 ∧
    ((reference memory p q n m).2 = 1 ↔ n = m ∧ Equal.matched memory p q n) ∧
    ((reference memory p q n m).2 = 0 ↔ ¬ (n = m ∧ Equal.matched memory p q n))

end Quic.BytesIs
