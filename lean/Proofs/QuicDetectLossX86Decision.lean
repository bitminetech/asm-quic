import Proofs.QuicDetectLossDecisionRule
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86AgeTest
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

def decisionTrace (p : Buffers) (gap cutoff : Address) :=
  gapTestTrace p ++ if 3 ≤ gap.toNat then [] else
    sentinelTestTrace p ++ if cutoff = unset then [] else ageTestTrace p

theorem decision_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (selected : eligible a.input.x.space ack pkt = true)
    (h : Visiting a s i item 390) (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item)
    (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (decisionTrace (buffers a)
      (largest a - packetNumberW a.input item) (cutoffW a.input.x)) s t ∧
      Visiting a t i item (if clearSlot a.input.x pkt then 447 else 417) ∧
      t.regs.rcx = infoW a.input item ∧ t.regs.r8 = packetTimeW a.input item := by
  have decision : clearSlot a.input.x pkt = decide
      (3 ≤ (largest a - packetNumberW a.input item).toNat ∨
        cutoffW a.input.x ≠ unset ∧ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat) :=
    a.input.lossDecision valid h.atSlot live someAck selected
  obtain ⟨u,g,hu,tag,num,stamp⟩ := gapTest_run e targets h info pn time
  unfold decisionTrace
  have yes : clearSlot a.input.x pkt = true ↔ (3 ≤ (largest a - packetNumberW a.input item).toNat ∨ cutoffW a.input.x ≠ unset ∧ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat) := by rw [decision,decide_eq_true_eq]
  by_cases big : 3 ≤ (largest a - packetNumberW a.input item).toNat
  · rw [if_pos big] at hu
    refine ⟨u,?_,?_,tag,stamp⟩
    · rw [if_pos big,List.append_nil];exact g
    · rw [if_pos (yes.mpr (.inl big))];exact hu
  rw [if_neg big] at hu
  rw [if_neg big]
  obtain ⟨v,c,hv,bits,key,sent⟩ := sentinelTest_run e targets hu tag num stamp
  by_cases early : cutoffW a.input.x = unset
  · rw [if_pos early] at hv
    have no : ¬ clearSlot a.input.x pkt = true := fun q =>
      (Or.resolve_left (yes.mp q) big).1 early
    refine ⟨v,?_,?_,bits,sent⟩
    · rw [if_pos early,List.append_nil];exact g.append c
    · rw [if_neg no];exact hv
  rw [if_neg early] at hv
  rw [if_neg early]
  obtain ⟨t,test,ht,flags,_,time'⟩ := ageTest_run e targets hv bits key sent
  refine ⟨t,g.append (c.append test),?_,flags,time'⟩
  have iff : clearSlot a.input.x pkt = true ↔ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat :=
    ⟨fun q => (Or.resolve_left (yes.mp q) big).2,fun q => yes.mpr (.inr ⟨early,q⟩)⟩
  simp only [iff];exact ht

end Quic.DetectLoss.Machine.X86_64
