import Expected.QuicV2Linked

namespace Quic.V2.Linked
open Quic.Put24.Contract (Profile Load)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem bound (p : Profile) : Bound p := by
  cases p <;> unfold Bound <;> decide +kernel

theorem target {p : Profile} (l : Load p) (e : Edge) (h : matchesCall p e = true) :
    e.site + l.slide + displacement p e.bytes = e.dest + l.slide := by
  simp only [matchesCall,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1.2,BitVec.add_assoc,BitVec.add_comm l.slide,BitVec.add_assoc]

theorem selected {p : Profile} (l : Load p) :
    l.actualCall + l.displacement = l.actualEntry := by
  rw [l.callIdentity,l.entryIdentity,← l.linkedTarget,BitVec.add_assoc,
      BitVec.add_comm l.slide,BitVec.add_assoc]

end Quic.V2.Linked
