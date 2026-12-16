import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86WriteDeadline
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

def pendingTrace (p : Buffers) (ptr stamp candidate : Address) (current : Address) :=
  dueTrace p ++ if candidate.toNat < stamp.toNat then [] else
    compareDeadlineTrace p ptr ++ if current.toNat ≤ candidate.toNat then [] else writeDeadlineTrace p ptr

theorem pending_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (h : Visiting a s i item 417) (time : s.regs.r8 = packetTimeW a.input item)
    (pending : PendingTimer a.input item i) :
    ∃ t, Steps (buffers a).entry (pendingTrace (buffers a) (spacePtr a)
      (packetTimeW a.input item) (candidateW a.input item) (deadlineW a.input.x i)) s t ∧
      Scanning a t (i+1) 291 := by
  obtain ⟨u,add,hu,sum⟩ := due_run e targets h time
  unfold pendingTrace
  by_cases wrap : (candidateW a.input item).toNat < (packetTimeW a.input item).toNat
  · rw [if_pos wrap] at hu
    rw [if_pos wrap,List.append_nil]
    exact ⟨u,add,hu.kept valid pending.keep (pending.overflow wrap)⟩
  rw [if_neg wrap] at hu ⊢
  obtain ⟨v,cmp,hv,value⟩ := compareDeadline_run e targets valid hu sum
  have next := pending.next.trans (if_neg wrap)
  by_cases later : (deadlineW a.input.x i).toNat ≤ (candidateW a.input item).toNat
  · rw [if_pos later] at hv
    rw [if_pos later,List.append_nil]
    have stay := pending.unchanged (next.trans (if_neg (Nat.not_lt.mpr later)))
    exact ⟨v,add.append cmp,hv.kept valid pending.keep stay⟩
  rw [if_neg later] at hv ⊢
  have eq := next.trans (if_pos (Nat.lt_of_not_ge later))
  rw [← eq] at value
  obtain ⟨t,store,ht⟩ := writeDeadline_run e targets hv pending value
  exact ⟨t,add.append (cmp.append store),ht⟩

end Quic.DetectLoss.Machine.X86_64
