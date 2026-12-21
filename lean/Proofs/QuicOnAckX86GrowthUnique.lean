import Proofs.QuicOnAckX86GrowthStop


namespace Quic.OnAck.X86_64
open X86
open Quic.OnAck.Registered
open Quic.CCAcked (TraceEvent relativeAddress)
open Quic.CCAckedRFC.X86_64 (expectedTrace bodyBase Fetched )

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem bodyUnique {b : Baseline.Address} {s t u : Cpu} {es fs : List TraceEvent}
    (left : CCAcked.X86_64.Fetched (bodyBase b) s es t)
    (right : CCAcked.X86_64.Fetched (bodyBase b) s fs u)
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

theorem gateMiss {b : Baseline.Address} {s : Cpu} (pc : s.rip = bodyBase b) :
    CCAckedRFC.X86_64.gateFetch b s = none := by
  unfold CCAckedRFC.X86_64.gateFetch
  rw [pc,bodyBase,relativeAddress,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [List.drop_eq_nil_of_le (by simp only [CCAckedRFC.X86_64.gateImage,List.length_map,List.length_range];decide)]
  rfl

theorem growthEmpty {b : Baseline.Address} {s t : Cpu} (h : Fetched b s [] t) : s = t := by
  cases h with
  | done => rfl
  | body _ path => cases path;rfl

theorem growthUnique {b : Baseline.Address} {s t u : Cpu} {es fs : List TraceEvent}
    (left : Fetched b s es t)
    (right : Fetched b s fs u)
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
        exact (growthEmpty more).symm.trans (growthEmpty tail)
      · rename_i miss
        rw [if_neg miss] at end2
        exact ih tail end1 end2
    | body pc _ => rw [gateMiss pc] at op;contradiction
  | body pc path =>
    cases right with
    | done => exact (show False from end2).elim
    | next _ op _ => rw [gateMiss pc] at op;contradiction
    | body _ other => exact bodyUnique path other end1 end2

end Quic.OnAck.X86_64
