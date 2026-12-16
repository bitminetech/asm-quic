import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64UpdateLatest
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

def lossFlagsTrace (a : Invocation os) (i : Nat) (item : Expected.Slot) (pkt : Packet) :=
  flagShiftTrace (buffers a) ++ (flightBitTrace (buffers a) ++
    (if pkt.inFlight = false then [] else updateLatestTrace (buffers a)) ++
      elicitingBitTrace (buffers a))

theorem lossFlags_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) {pkt : Packet} (live : item.live = some pkt)
    (lost : clearSlot a.input.x pkt = true) (h : Visiting a s i item 364)
    (info : reg s 9 = infoW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (lossFlagsTrace a i item pkt) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 508 else 392) (prefixCursor a.input.x i) ∧
      reg t 11 = packetTimeW a.input item := by
  have result := a.input.advanceLatest valid h.atSlot live lost
  obtain ⟨u,shift,hu,bits,stamp⟩ := flagShift_run e h info time
  obtain ⟨v,test,hv,flags,stamp'⟩ := flightBit_run e valid live hu bits stamp
  unfold lossFlagsTrace
  by_cases idle : pkt.inFlight = false
  · rw [if_pos idle] at hv
    rw [if_pos idle,List.append_nil]
    rw [idle,if_neg (by decide : ¬ false = true)] at result
    obtain ⟨t,gate,ht,_,sent⟩ := elicitingBit_run e valid live (hv.track result) flags stamp'
    exact ⟨t,shift.append (test.append gate),ht,sent⟩
  rw [if_neg idle] at hv ⊢
  rw [if_pos (show pkt.inFlight = true by simpa using idle)] at result
  obtain ⟨w,update,hw,bits',send⟩ := updateLatest_run e hv flags stamp' result
  obtain ⟨t,gate,ht,_,sent⟩ := elicitingBit_run e valid live hw bits' send
  exact ⟨t,shift.append ((test.append update).append gate),ht,sent⟩

end Quic.DetectLoss.Machine.ARM64
