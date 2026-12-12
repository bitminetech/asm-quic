import Expected.QuicCidIsReference
import Proofs.QuicBytesIsReference

namespace Quic.CidIs

theorem referenceCorrect : ReferenceExpected := by
  intro memory p cid count length
  by_cases valid : count ≤ CidPut.wireLimit ∧ length ≤ CidPut.wireLimit
  · simpa [reference, valid, Matches, valid.1] using
      BytesIs.referenceCorrect memory p (Equal.address cid payloadOffset) count length
  · have noMatch : ¬ Matches memory p cid count length := by
      intro ⟨same, bound, _⟩
      exact valid ⟨bound, same ▸ bound⟩
    simp [reference, valid, noMatch]

theorem referenceCompare {memory p cid count length}
    (same : count = length) (valid : count ≤ CidPut.wireLimit) :
    reference memory p cid count length =
      Equal.reference memory p (Equal.address cid payloadOffset) count := by
  subst length
  simp [reference, valid, BytesIs.reference]

theorem referenceMismatch {memory p cid count length}
    (mismatch : ¬ (count = length ∧ count ≤ CidPut.wireLimit)) :
    reference memory p cid count length = (0, 0) := by
  by_cases valid : count ≤ CidPut.wireLimit ∧ length ≤ CidPut.wireLimit
  · have different : count ≠ length := fun h => mismatch ⟨h, valid.1⟩
    simp [reference, valid, BytesIs.reference, different]
  · simp [reference, valid]

end Quic.CidIs
