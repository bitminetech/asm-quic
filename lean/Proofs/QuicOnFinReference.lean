import Reference.QuicOnFin
import Proofs.QuicFinishedMacReference

namespace Quic.OnFin

theorem accepts (x : Input) (wire : List UInt8) :
    reference x wire = 0 ↔ wire = (Quic.FinishedMac.reference x).mac := by
  have h := (Quic.FinishedMac.sizes x).2
  by_cases eq : wire = (Quic.FinishedMac.reference x).mac
  · simp [reference,check,eq,h]
  · simp [reference,check,eq,decodeError,decryptError]
    split <;> decide

theorem wrongLength (x : Input) (wire : List UInt8) (h : wire.length ≠ 32) :
    reference x wire = 306 := by simp [reference,h,decodeError]

theorem mismatch (x : Input) (wire : List UInt8) (h : wire.length = 32)
    (bad : wire ≠ (Quic.FinishedMac.reference x).mac) :
    reference x wire = 307 := by simp [reference,h,check,bad,decryptError]

end Quic.OnFin

#print axioms Quic.OnFin.accepts
#print axioms Quic.OnFin.wrongLength
#print axioms Quic.OnFin.mismatch
