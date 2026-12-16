import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86UpdateLatest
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

def lossFlagsTrace (a : Invocation os) (i : Nat) (item : Expected.Slot) (pkt : Packet) :=
  flagShiftTrace (buffers a) ++ (flightBitTrace (buffers a) ++
    (if pkt.inFlight = false then [] else updateLatestTrace (buffers a) (packetTimeW a.input item) (latestLossW a.input.x i)) ++
      elicitingBitTrace (buffers a))

theorem lossFlags_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) {pkt : Packet} (live : item.live = some pkt)
    (lost : clearSlot a.input.x pkt = true) (h : Visiting a s i item 447)
    (info : s.regs.rcx = infoW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (lossFlagsTrace a i item pkt) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 590 else 473) (prefixCursor a.input.x i) ∧
      t.regs.r8 = packetTimeW a.input item := by
  have result := a.input.advanceLatest valid h.atSlot live lost
  obtain ⟨u,shift,hu,bits,stamp⟩ := flagShift_run e targets h info time
  obtain ⟨v,test,hv,flags,stamp'⟩ := flightBit_run e targets valid live hu bits stamp
  unfold lossFlagsTrace
  by_cases idle : pkt.inFlight = false
  · rw [if_pos idle] at hv
    rw [if_pos idle,List.append_nil]
    rw [idle,if_neg (by decide : ¬ false = true)] at result
    obtain ⟨t,gate,ht,_,sent⟩ := elicitingBit_run e targets valid live (hv.track result) flags stamp'
    exact ⟨t,shift.append (test.append gate),ht,sent⟩
  rw [if_neg idle] at hv ⊢
  rw [if_pos (show pkt.inFlight = true by simpa using idle)] at result
  obtain ⟨w,update,hw,bits',send⟩ := updateLatest_run e targets hv flags stamp' result
  obtain ⟨t,gate,ht,_,sent⟩ := elicitingBit_run e targets valid live hw bits' send
  exact ⟨t,shift.append ((test.append update).append gate),ht,sent⟩

end Quic.DetectLoss.Machine.X86_64
