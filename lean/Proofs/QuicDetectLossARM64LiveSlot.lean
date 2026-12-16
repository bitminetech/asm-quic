import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetainTimer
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

def liveSlotTrace (a : Invocation os) (i : Nat) (item : Expected.Slot) (ack : Nat) (pkt : Packet) :=
  selectionTrace (buffers a) item a.input.x.space ack pkt ++
    if eligible a.input.x.space ack pkt then
      decisionTrace (buffers a) (largest a - packetNumberW a.input item) (cutoffW a.input.x) ++
        if clearSlot a.input.x pkt then [] else pendingTrace (buffers a) (spacePtr a)
          (packetTimeW a.input item) (candidateW a.input item)
    else []

theorem liveSlot_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (h : Visiting a s i item 280) (info : reg s 9 = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (liveSlotTrace a i item ack pkt) s t ∧
      (if clearSlot a.input.x pkt then
        Visiting a t i item 364 ∧ reg t 9 = infoW a.input item ∧ reg t 11 = packetTimeW a.input item
       else Scanning a t (i+1) 220) := by
  obtain ⟨u,selection,hu⟩ := selection_run e valid store live someAck h info
  unfold liveSlotTrace
  by_cases ok : eligible a.input.x.space ack pkt = true
  · rw [if_pos ok] at hu ⊢
    obtain ⟨visit,tag,num,stamp⟩ := hu
    obtain ⟨v,test,hv,flags,sent⟩ := decision_run e valid live someAck ok visit tag num stamp
    by_cases lost : clearSlot a.input.x pkt = true
    · rw [if_pos lost] at hv
      refine ⟨v,?_,?_⟩
      · rw [if_pos lost,List.append_nil];exact selection.append test
      · rw [if_pos lost];exact ⟨hv,flags,sent⟩
    rw [if_neg lost] at hv
    have pending := a.input.pendingTimer valid h.atSlot live someAck ok (Bool.eq_false_iff.mpr lost)
    obtain ⟨t,path,ht⟩ := pending_run e valid hv sent pending
    refine ⟨t,?_,?_⟩
    · rw [if_neg lost];exact selection.append (test.append path)
    · rw [if_neg lost];exact ht
  · rw [if_neg ok] at hu
    have skip : ¬ clearSlot a.input.x pkt = true := by simp [clearSlot,someAck,ok]
    refine ⟨u,?_,?_⟩
    · rw [if_neg ok,List.append_nil];exact selection
    · rw [if_neg skip];exact hu

end Quic.DetectLoss.Machine.ARM64
