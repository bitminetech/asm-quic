import Proofs.QuicRxLimitsRISCV64Plan

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def tail : List Nat := [102,106,108]
def flowExit : List Nat := [96,98] ++ tail
def finalExit : List Nat := [100] ++ tail

def successTail (r : Request) : List Nat :=
  [86,88] ++ (if r.declaresFinal = 0 then [] else [90,94]) ++ tail

def creditPath (s : ReceiveState) (r : Request) : List Nat :=
  [40,44] ++
  if s.streamMax < r.endOffset then flowExit
  else [48] ++
    if r.endOffset ≤ s.streamSeen then successTail r
    else [52,56,60,64,66] ++
      if wrapped s r then flowExit
      else [70,74] ++
        if s.connectionMax < wrappedTotal s r then flowExit
        else [78,82] ++ successTail r

def finishCheck (s : ReceiveState) (r : Request) : List Nat :=
  [36] ++ if regressed s r then finalExit else creditPath s r

def finalPath (s : ReceiveState) (r : Request) : List Nat :=
  [10,12,16] ++
  if s.streamFinal < r.endOffset then finalExit
  else [20,24] ++
    if r.declaresFinal = 0 then creditPath s r
    else [26,28] ++
      if s.streamFinal = noFinal then finishCheck s r
      else [32] ++
        if s.streamFinal ≠ r.endOffset then finalExit else finishCheck s r

def route (s : ReceiveState) (r : Request) : List Nat :=
  [0,2,6] ++ if exceedsEnd r then flowExit else finalPath s r

/-- Only accepted contributions and the one status word can be stored. -/
def modifiedMachine (p : Public) (g : Guest) : RAMMachine :=
  let out := wordOutcome p.state p.request
  let b := p.buffers
  let grown :=
    if out.decision = .accepted ∧ advances p.state p.request then
      patchWord (patchWord g.machine (g.physicalAt (address b.stream 320)) out.state.streamSeen)
        (g.physicalAt (address b.connection 2136)) out.state.connectionSeen
    else g.machine
  let finished :=
    if out.decision = .accepted ∧ p.request.declaresFinal ≠ 0 then
      patchWord grown (g.physicalAt (address b.stream 328)) out.state.streamFinal
    else grown
  patchWord finished (g.physicalAt b.output) out.decision.transportError

def trace (l : Load .linuxRV) (p : Public) : List Access :=
  (route p.state p.request).map (expectedObservation l p.buffers)

private theorem route_checked (s : ReceiveState) (r : Request) :
    ((route s r).all fun i => decide (i ∈ sites)) = true ∧
    (route s r).length ≤ 40 ∧ LoadsBeforeStores (route s r) = true := by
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

theorem route_valid (s : ReceiveState) (r : Request) :
    ((route s r).all fun i => decide (i ∈ sites)) = true ∧ (route s r).length ≤ 40 :=
  ⟨(route_checked s r).1, (route_checked s r).2.1⟩

theorem route_loads_before_stores (s : ReceiveState) (r : Request) :
    LoadsBeforeStores (route s r) = true :=
  (route_checked s r).2.2

end Quic.RxLimits.RISCV64
