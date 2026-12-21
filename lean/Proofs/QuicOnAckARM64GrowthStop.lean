import Proofs.QuicOnAckGrowthEnd
import Proofs.QuicCCAckedRFCARM64Baseline

namespace Quic.OnAck.ARM64
open Quic.OnAck.Registered
open Quic.CCAcked (TraceEvent relativeAddress)
open Quic.CCAckedRFC.ARM64 (expectedTrace bodyBase program )
open Quic.CCAcked.ARM64 (Fetched)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def growthReturn (b : Baseline.Address) := ReturnsAt b [12,136,144]

theorem growthStops (b : Baseline.Address) (s : Arm64.State) :
    EndsWith (growthReturn b) (expectedTrace b s) := by
  unfold growthReturn expectedTrace CCAcked.ARM64.expectedTrace
  dsimp only
  unfold bodyBase
  simp only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  repeat' first
    | apply EndsWith.branch
    | refine EndsWith.division ?_ ?_
    | refine EndsWith.single ?_
    | refine EndsWith.step ?_ ?_
  all_goals
    first
    | (intro i hi
       simp only [List.append_assoc,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hi
       rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    | skip
  all_goals
    try simp only [Prod.fst]
    first
    | (rw [bodyOffset];decide)
    | (rw [returnOffset];decide)
    | (unfold ReturnsAt;rw [BitVec.sub_self];decide)

def growthRaw (b : Buffers) (s t : Arm64.State) : Prop :=
  ∃ es, EndsWith (growthReturn (b.child .growth)) es ∧
    Fetched (program (b.child .growth)) s es t

end Quic.OnAck.ARM64
