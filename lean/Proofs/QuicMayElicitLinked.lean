import Expected.QuicMayElicitLinked
import Proofs.QuicMayElicit

namespace Quic.MayElicit

open Quic.Put24.Contract Quic.RingFree.Registered

theorem compose (m : Machine p) (certificate : Baseline.Equal m.Requirements)
    (evaluate : Input → Word → Word) (dataflow : Expected evaluate) :
    ExpectedLinked m evaluate := by
  intro load s gateSP connection input entry
  rcases entry with ⟨admitted, _, callAddress, _, _, _, count, capacity⟩
  have gateToCall : (coordinates p).gate + callOffset p = (coordinates p).call := by
    cases p <;> decide
  have callAt : ((coordinates p).gate + load.slide) + callOffset p = load.actualCall := by
    rw [load.callIdentity, callAddress, ← gateToCall]
    bv_omega
  have target := certificate.callingConvention.1 load
  obtain ⟨t, fetched⟩ := certificate.terminationAndBounds.1 load s admitted
  have returned := certificate.callingConvention.2 load s _ t admitted fetched
  have status := certificate.referenceStatus load s _ t admitted fetched
  have output := certificate.referenceOutput load s _ t admitted fetched
  have cutpoint : RingCutpoint input (m.word s) := by
    rw [RingCutpoint, Machine.word, result, count, capacity]
  exact ⟨callAt, target, t, m.word s, fetched, returned, status,
    output.1, output.2, dataflow input (m.word s) cutpoint⟩

end Quic.MayElicit
