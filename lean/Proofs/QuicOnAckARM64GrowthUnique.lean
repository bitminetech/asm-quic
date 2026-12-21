import Proofs.QuicOnAckARM64GrowthStop


namespace Quic.OnAck.ARM64
open Quic.OnAck.Registered
open Quic.CCAcked (TraceEvent relativeAddress)
open Quic.CCAckedRFC.ARM64 (expectedTrace bodyBase program )
open Quic.CCAcked.ARM64 (Fetched)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem growthUnique {b : Baseline.Address} {s t u : Arm64.State} {es fs : List TraceEvent}
    (left : Fetched (program b) s es t)
    (right : Fetched (program b) s fs u)
    (end1 : EndsWith (growthReturn b) es) (end2 : EndsWith (growthReturn b) fs) : t = u := by
  induction left generalizing fs u with
  | done => exact (show False from end1).elim
  | next _ op more ih =>
    cases right with
    | done => exact (show False from end2).elim
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      rw [EndsWith] at end1 end2
      split at end1
      · rename_i hit
        rw [if_pos hit] at end2
        subst_vars
        cases tail
        cases more
        rfl
      · rename_i miss
        rw [if_neg miss] at end2
        exact ih tail end1 end2


end Quic.OnAck.ARM64
