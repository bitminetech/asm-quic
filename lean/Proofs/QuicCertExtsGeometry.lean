import Proofs.QuicCertExtsRoute
import Proofs.QuicCertExtsSite

namespace Quic.CertExts.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {p : Profile} {b : Buffers}

theorem Geometry.isolated (g : Geometry p b) : Separate p b := by
  have der : (b.parser p).Contains b.derEntry := by
    have pos : 0 < DerNext.imageExtent p := by cases p <;> decide
    change b.derEntry.toNat ≤ b.derEntry.toNat ∧
      b.derEntry.toNat < b.derEntry.toNat + (DerNext.prefixSize p + DerNext.imageExtent p)
    omega
  have policy : (b.policy p).Contains b.policyEntry := by
    have pos : 0 < ExtUnderstood.imageExtent p := by cases p <;> decide
    change b.policyEntry.toNat ≤ b.policyEntry.toNat ∧
      b.policyEntry.toNat < b.policyEntry.toNat + ExtUnderstood.imageExtent p
    omega
  have parserApart : (b.code p).Disjoint (b.parser p) :=
    List.pairwise_iff_getElem.mp g.apart 2 3 (by change 2 < 5; decide) (by change 3 < 5; decide) (by decide)
  have policyApart : (b.code p).Disjoint (b.policy p) :=
    List.pairwise_iff_getElem.mp g.apart 2 4 (by change 2 < 5; decide) (by change 4 < 5; decide) (by decide)
  have other : (b.parser p).Disjoint (b.policy p) :=
    List.pairwise_iff_getElem.mp g.apart 3 4 (by change 3 < 5; decide) (by change 4 < 5; decide) (by decide)
  have ne : b.derEntry ≠ b.policyEntry := fun eq => other _ der (eq.symm ▸ policy)
  refine ⟨?_, ?_, g.returns _ (by simp [Buffers.writes,Buffers.images]), ?_⟩
  · intro k h
    cases k
    · exact parserApart _ h der
    · exact policyApart _ h policy
  · intro k j same
    cases k <;> cases j <;> first | rfl | exact (ne same).elim | exact (ne same.symm).elim
  · intro k h
    cases k
    · change b.derEntry = b.ret at h
      exact g.returns (b.parser p) (by simp [Buffers.writes,Buffers.images]) (h ▸ der)
    · change b.policyEntry = b.ret at h
      exact g.returns (b.policy p) (by simp [Buffers.writes,Buffers.images]) (h ▸ policy)

end Quic.CertExts.Registered
