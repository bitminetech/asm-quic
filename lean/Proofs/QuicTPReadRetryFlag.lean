import Proofs.QuicTPReadIdentity

namespace Quic.TPRead.Registered
open Quic.HeapAlloc (Bytes readLE)

theorem retryClear (m : Bytes) :
    BitVec.ofNat 64 (readLE m 72 8) &&& 2048 = 0 ↔ (context m).retried = false := by
  change BitVec.ofNat 64 (readLE m 72 8) &&& bit 11 = 0 ↔ (readLE m 72 8).testBit 11 = false
  constructor
  · intro eq
    have h := congrArg (fun v : BitVec 64 => v.getLsbD 11) eq
    simp only [BitVec.getLsbD_and,bit_set _ _ (by decide : 11 < 64),BitVec.getLsbD_ofNat] at h
    simpa using h
  · intro clear
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,bit_set _ _ hi,BitVec.getLsbD_ofNat]
    by_cases eq : i = 11 <;> simp [eq,clear]

end Quic.TPRead.Registered
