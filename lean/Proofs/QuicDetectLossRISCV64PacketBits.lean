import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64UpdateLatest
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

def lossFlagsTrace (a : Invocation) (i : Nat) (item : Expected.Slot) (pkt : Packet) :=
  flagShiftTrace (buffers a) ++ (flightBitTrace (buffers a) ++
    (if pkt.inFlight = false then [] else updateLatestTrace (buffers a) (packetTimeW a.input item) (latestLossW a.input.x i)) ++
      elicitingBitTrace (buffers a))

theorem lossFlags_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) {pkt : Packet} (live : item.live = some pkt)
    (lost : clearSlot a.input.x pkt = true) (h : Visiting a s i item 310)
    (info : HasWord s 5 (infoW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (lossFlagsTrace a i item pkt) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 424 else 336) (prefixCursor a.input.x i) ∧
      HasWord t 7 (packetTimeW a.input item) := by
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

end Quic.DetectLoss.Machine.RISCV64
