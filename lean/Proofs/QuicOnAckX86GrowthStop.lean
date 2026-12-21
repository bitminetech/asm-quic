import Proofs.QuicOnAckGrowthEnd
import Proofs.QuicCCAckedRFCX86_64Baseline

namespace Quic.OnAck.X86_64
open X86
open Quic.OnAck.Registered
open Quic.CCAcked (TraceEvent relativeAddress)
open Quic.CCAckedRFC.X86_64 (expectedTrace bodyBase Fetched )

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def growthReturn (b : Baseline.Address) := ReturnsAt b [10,101,107]

theorem growthStops (b : Baseline.Address) (s : Cpu) :
    EndsWith (growthReturn b) (expectedTrace b s) := by
  unfold growthReturn expectedTrace CCAcked.X86_64.expectedTrace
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
       rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    | skip
  all_goals
    try simp only [Prod.fst]
    first
    | (rw [bodyOffset];decide)
    | (rw [returnOffset];decide)
    | (unfold ReturnsAt;rw [BitVec.sub_self];decide)

def growthRaw (b : Buffers) (s t : Cpu) : Prop :=
  ∃ es, EndsWith (growthReturn (b.child .growth)) es ∧
    Fetched (b.child .growth) s es t

end Quic.OnAck.X86_64
