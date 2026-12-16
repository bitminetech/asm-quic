import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86UseCurrent
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def chooseTrace (p : Buffers) (s : Option SpanSweep) (bar : Address) :=
  readEarliestTrace p ++ (emptySpanTrace p ++
    if earliestW s = 0 then useCurrentTrace p else
      noBarrierTrace p ++ if bar = 0 then [] else
        readPreviousTrace p ++ (sameEndpointTrace p ++
          if bar = lastW s then [] else useCurrentTrace p))

theorem choose_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tracking a s i item 537 q)
    (time : s.regs.r8 = packetTimeW a.input item) (ack : s.regs.rdx = bar) :
    ∃ t, Steps (buffers a).entry (chooseTrace (buffers a) q.2 bar) s t ∧
      Tracking a t i item 565 q ∧ t.regs.r8 = packetTimeW a.input item ∧
      t.regs.r9 = chooseStart q.2 bar (packetTimeW a.input item) := by
  obtain ⟨u,read,hu,stamp,barrier,first⟩ := readEarliest_run e targets h time ack
  obtain ⟨v,test,hv,ts,b,low⟩ := emptySpan_run e targets hu stamp barrier first
  unfold chooseTrace chooseStart
  by_cases empty : earliestW q.2 = 0
  · rw [if_pos empty] at hv
    obtain ⟨t,move,ht⟩ := useCurrent_run e targets hv ts
    rw [if_pos empty,if_pos empty]
    exact ⟨t,read.append (test.append move),ht⟩
  rw [if_neg empty] at hv
  rw [if_neg empty,if_neg empty]
  obtain ⟨w,check,hw,t0,b0,val⟩ := noBarrier_run e targets hv ts b low
  by_cases none : bar = 0
  · rw [if_pos none] at hw
    rw [if_pos none,List.append_nil,if_pos none]
    exact ⟨w,read.append (test.append check),hw,t0,val⟩
  rw [if_neg none] at hw
  rw [if_neg none,if_neg none]
  obtain ⟨y,prev,hy,t1,b1,last⟩ := readPrevious_run e targets hw t0 b0
  obtain ⟨z,cmp,hz,t2,_,word⟩ := sameEndpoint_run e targets hy t1 b1 last
  by_cases endpoint : bar = lastW q.2
  · rw [if_pos endpoint] at hz
    rw [if_pos endpoint,List.append_nil,if_pos endpoint]
    exact ⟨z,read.append (test.append (check.append (prev.append cmp))),hz,t2,word⟩
  rw [if_neg endpoint] at hz
  rw [if_neg endpoint,if_neg endpoint]
  obtain ⟨t,move,ht⟩ := useCurrent_run e targets hz t2
  exact ⟨t,read.append (test.append (check.append (prev.append (cmp.append move)))),ht⟩

end Quic.DetectLoss.Machine.X86_64
