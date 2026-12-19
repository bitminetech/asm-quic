import Proofs.QuicCryptoOutMath
import Expected.QuicCryptoOutEntry

namespace Quic.CryptoOut.Input

def Enough (x : Input) : Prop :=
  x.request.count ≤ 4080 ∧ x.used ≤ 7440 - x.request.count ∧ x.queued ≤ 4080 - x.request.count

theorem enough_iff (x : Input) :
    x.Enough ↔ x.used + x.request.count ≤ TlsAppend.capacity ∧ x.queued + x.request.count ≤ room :=
  (capacityTest _ _ _).symm

theorem reject (x : Input) (h : ¬ x.Enough) : x.answer = ⟨1,x.arena⟩ := by
  unfold answer reference
  dsimp only
  exact if_neg (mt x.enough_iff.mpr h)

end Quic.CryptoOut.Input
