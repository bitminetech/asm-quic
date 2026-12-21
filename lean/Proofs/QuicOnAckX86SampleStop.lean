import Proofs.QuicOnAckStops
import Proofs.QuicRTTSampleX86_64Baseline

namespace Quic.OnAck.X86_64
open X86
open Quic.OnAck.Registered
open Quic.RTTSample (TraceEvent relativeAddress)
open Quic.RTTSample.X86_64 (Fetched expectedTrace)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def sampleRet (b : Baseline.Address) := relativeAddress b 238

theorem sampleStops (b : Baseline.Address) (s : Cpu) :
    StopsAt (sampleRet b) (expectedTrace b s) := by
  unfold sampleRet expectedTrace
  dsimp only
  refine StopsAt.pair ?_ ?_ rfl
  case refine_2 => simp [relativeAddress]
  simp only [List.map_cons,List.map_nil]
  repeat' first
    | apply BeforeRet.append
    | apply BeforeRet.choose
    | refine BeforeRet.single (by decide) ?_
    | exact BeforeRet.nil

def sampleRaw (b : Buffers) (s t : Cpu) : Prop :=
  ∃ es, StopsAt (sampleRet (b.child .rtt)) es ∧
    Fetched (b.child .rtt) s es t

theorem sampleUnique {b : Baseline.Address} {s t u : Cpu} {es fs : List TraceEvent}
    (left : Fetched b s es t)
    (right : Fetched b s fs u)
    (end1 : StopsAt (sampleRet b) es) (end2 : StopsAt (sampleRet b) fs) : t = u := by
  induction left generalizing fs u with
  | done => exact (show False from end1).elim
  | next _ op more ih =>
    cases right with
    | done => exact (show False from end2).elim
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      rw [StopsAt] at end1 end2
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

end Quic.OnAck.X86_64
