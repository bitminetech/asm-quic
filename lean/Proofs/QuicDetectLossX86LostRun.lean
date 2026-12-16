import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SweepRun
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

def lostTrace (a : Invocation os) (i : Nat) (item : Expected.Slot) (pkt : Packet) :=
  lossFlagsTrace a i item pkt ++ if pkt.ackEliciting = false then [] else
    sampleCheckTrace (buffers a) (connection a) ++
      if a.input.x.firstRTT.any (· < pkt.timeSent) = false then [] else
        sweepTrace a (prefixCursor a.input.x i) pkt.timeSent

theorem lost_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) (lost : clearSlot a.input.x pkt = true)
    (h : Visiting a s i item 447) (info : s.regs.rcx = infoW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (lostTrace a i item pkt) s t ∧
      Tracking a t i item 590 (prefixCursor a.input.x (i+1)) := by
  obtain ⟨u,flags,hu,stamp⟩ := lossFlags_run e targets valid live lost h info time
  have next := (prefix_lost a.input.x i item pkt h.atSlot live lost).2.2.2
  unfold lostTrace
  by_cases quiet : pkt.ackEliciting = false
  · rw [if_pos quiet] at hu
    simp only [quiet,Bool.false_and,Bool.false_eq_true,if_false] at next
    rw [if_pos quiet,List.append_nil,next]
    exact ⟨u,flags,hu⟩
  rw [if_neg quiet] at hu ⊢
  have ack : pkt.ackEliciting = true := by simpa using quiet
  simp only [ack,Bool.true_and] at next
  obtain ⟨v,check,hv,send⟩ := sampleCheck_run e targets valid live hu stamp
  by_cases early : a.input.x.firstRTT.any (· < pkt.timeSent) = false
  · rw [if_pos early] at hv
    simp only [early,Bool.false_eq_true,if_false] at next
    rw [if_pos early,List.append_nil,next]
    exact ⟨v,flags.append check,hv⟩
  rw [if_neg early] at hv ⊢
  have later : a.input.x.firstRTT.any (· < pkt.timeSent) = true := by simpa using early
  rw [if_pos later] at next
  obtain ⟨t,scan,ht⟩ := sweep_run e targets valid store live hv send (prefix_tail _ _)
    (a.input.spanBound valid h.atSlot live)
  rw [next]
  exact ⟨t,flags.append (check.append scan),ht⟩

end Quic.DetectLoss.Machine.X86_64
