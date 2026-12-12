import Proofs.QuicRxLimitsX86_64Memory

set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

def tail : List Nat := [37,38,39]
def flowExit : List Nat := [34,35] ++ tail
def finalExit : List Nat := [36] ++ tail

def successTail (r : Request) : List Nat :=
  [29,30,31] ++ (if r.declaresFinal = 0 then [] else [32,33]) ++ tail

def creditPath (s : ReceiveState) (r : Request) : List Nat :=
  [17,18] ++
  if s.streamMax < r.endOffset then flowExit
  else [19,20] ++
    if r.endOffset ≤ s.streamSeen then successTail r
    else [21,22,23,24] ++
      if wrapped s r then flowExit
      else [25,26] ++
        if s.connectionMax < wrappedTotal s r then flowExit
        else [27,28] ++ successTail r

def finishCheck (s : ReceiveState) (r : Request) : List Nat :=
  [15,16] ++ if regressed s r then finalExit else creditPath s r

def finalPath (s : ReceiveState) (r : Request) : List Nat :=
  [4,5,6,7] ++
  if s.streamFinal < r.endOffset then finalExit
  else [8,9,10] ++
    if r.declaresFinal = 0 then creditPath s r
    else [11,12] ++
      if s.streamFinal = noFinal then finishCheck s r
      else [13,14] ++
        if s.streamFinal ≠ r.endOffset then finalExit else finishCheck s r

def route (s : ReceiveState) (r : Request) : List Nat :=
  [0,1,2,3] ++ if exceedsEnd r then flowExit else finalPath s r

def modifiedMemory (p : Public) (m : Mem) : Mem :=
  let out := wordOutcome p.state p.request
  let b := p.buffers
  let grown :=
    if out.decision = .accepted ∧ advances p.state p.request then
      (m.writeSize .q (address b.stream 320) out.state.streamSeen).writeSize .q
        (address b.connection 2136) out.state.connectionSeen
    else m
  let finished :=
    if out.decision = .accepted ∧ p.request.declaresFinal ≠ 0 then
      grown.writeSize .q (address b.stream 328) out.state.streamFinal
    else grown
  finished.writeSize .q b.output out.decision.transportError

theorem route_valid (s : ReceiveState) (r : Request) :
    ((route s r).all (· < 40)) = true ∧ (route s r).length ≤ 40 := by
  unfold route finalPath finishCheck creditPath successTail flowExit finalExit tail
  all_goals first | decide +kernel | (by_cases over : exceedsEnd r <;> first | simp only [if_pos over] | simp only [if_neg over] | skip)
  all_goals first | decide +kernel | (by_cases bad : s.streamFinal < r.endOffset <;> first | simp only [if_pos bad] | simp only [if_neg bad] | skip)
  all_goals first | decide +kernel | (by_cases term : r.declaresFinal = 0 <;> first | simp only [if_pos term] | simp only [if_neg term] | skip)
  all_goals first | decide +kernel | (by_cases known : s.streamFinal = noFinal <;> first | simp only [if_pos known] | simp only [if_neg known] | skip)
  all_goals first | decide +kernel | (by_cases changeFinal : s.streamFinal ≠ r.endOffset <;> first | simp only [if_pos changeFinal] | simp only [if_neg changeFinal] | skip)
  all_goals first | decide +kernel | (by_cases regress : regressed s r <;> first | simp only [if_pos regress] | simp only [if_neg regress] | skip)
  all_goals first | decide +kernel | (by_cases stream : s.streamMax < r.endOffset <;> first | simp only [if_pos stream] | simp only [if_neg stream] | skip)
  all_goals first | decide +kernel | (by_cases replay : r.endOffset ≤ s.streamSeen <;> first | simp only [if_pos replay] | simp only [if_neg replay] | skip)
  all_goals first | decide +kernel | (by_cases carry : wrapped s r <;> first | simp only [if_pos carry] | simp only [if_neg carry] | skip)
  all_goals first | decide +kernel | (by_cases credit : s.connectionMax < wrappedTotal s r <;> first | simp only [if_pos credit] | simp only [if_neg credit] | skip)
  all_goals decide +kernel

end Quic.RxLimits.X86_64
