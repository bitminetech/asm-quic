import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64WriteDeadline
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

def pendingTrace (p : Buffers) (ptr stamp candidate : Address) :=
  dueTrace p ++ if candidate.toNat < stamp.toNat then [] else
    compareDeadlineTrace p ptr ++ writeDeadlineTrace p ptr

theorem pending_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : Visiting a s i item 336) (time : reg s 11 = packetTimeW a.input item)
    (pending : PendingTimer a.input item i) :
    ∃ t, Steps (buffers a).entry (pendingTrace (buffers a) (spacePtr a)
      (packetTimeW a.input item) (candidateW a.input item)) s t ∧
      Scanning a t (i+1) 220 := by
  obtain ⟨u,add,hu,sum⟩ := due_run e h time
  unfold pendingTrace
  by_cases wrap : (candidateW a.input item).toNat < (packetTimeW a.input item).toNat
  · rw [if_pos wrap] at hu
    rw [if_pos wrap,List.append_nil]
    exact ⟨u,add,hu.kept valid pending.keep (pending.overflow wrap)⟩
  rw [if_neg wrap] at hu ⊢
  obtain ⟨v,cmp,hv,value⟩ := compareDeadline_run e valid hu sum pending wrap
  obtain ⟨t,store,ht⟩ := writeDeadline_run e hv pending value
  exact ⟨t,add.append (cmp.append store),ht⟩

end Quic.DetectLoss.Machine.ARM64
