import Expected.QuicBytesIsReference
import Proofs.QuicEqualReference

namespace Quic.BytesIs

theorem referenceCorrect : ReferenceExpected := by
  intro memory p q n m
  by_cases lengths : n = m
  · simpa [reference, lengths] using Equal.referenceCorrect memory p q m
  · simp [reference, lengths]

end Quic.BytesIs
