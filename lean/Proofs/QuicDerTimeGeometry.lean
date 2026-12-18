import Proofs.QuicDerTimeRoute
import Proofs.QuicDerTimeSite

namespace Quic.DerTime.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {p : Profile} {b : Buffers}

theorem Geometry.isolated (g : Geometry p b) : Separate p b := by
  have child : (b.parser p).Contains b.digitsEntry := by
    have pos : 0 < DerDigits.imageExtent p := by cases p <;> decide
    change b.digitsEntry.toNat ≤ b.digitsEntry.toNat ∧
      b.digitsEntry.toNat < b.digitsEntry.toNat + DerDigits.imageExtent p
    omega
  have dis : (b.code p).Disjoint (b.parser p) :=
    List.pairwise_iff_getElem.mp g.apart 2 3 (by change 2 < 4; decide) (by change 3 < 4; decide) (by decide)
  refine ⟨fun _ h => dis _ h child, ?_, g.returns _ (by simp [Buffers.writes,Buffers.images]), ?_⟩
  · intro k j _
    cases k; cases j; rfl
  · intro k h
    change b.digitsEntry = b.ret at h
    exact g.returns (b.parser p) (by simp [Buffers.writes,Buffers.images]) (h ▸ child)

end Quic.DerTime.Registered
