import Proofs.QuicDetectLossDecisionRule
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64AgeTest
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

def decisionTrace (p : Buffers) (gap cutoff : Address) :=
  gapTestTrace p ++ if 3 ≤ gap.toNat then [] else
    sentinelTestTrace p ++ if cutoff = unset then [] else ageTestTrace p

theorem decision_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (selected : eligible a.input.x.space ack pkt = true)
    (h : Visiting a s i item 268) (info : HasWord s 5 (infoW a.input item)) (pn : HasWord s 6 (packetNumberW a.input item))
    (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (decisionTrace (buffers a)
      (largest a - packetNumberW a.input item) (cutoffW a.input.x)) s t ∧
      Visiting a t i item (if clearSlot a.input.x pkt then 310 else 288) ∧
      HasWord t 5 (infoW a.input item) ∧ HasWord t 7 (packetTimeW a.input item) := by
  have decision : clearSlot a.input.x pkt = decide
      (3 ≤ (largest a - packetNumberW a.input item).toNat ∨
        cutoffW a.input.x ≠ unset ∧ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat) :=
    a.input.lossDecision valid h.atSlot live someAck selected
  obtain ⟨u,g,hu,tag,num,stamp⟩ := gapTest_run e h info pn time
  unfold decisionTrace
  have yes : clearSlot a.input.x pkt = true ↔ (3 ≤ (largest a - packetNumberW a.input item).toNat ∨ cutoffW a.input.x ≠ unset ∧ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat) := by rw [decision,decide_eq_true_eq]
  by_cases big : 3 ≤ (largest a - packetNumberW a.input item).toNat
  · rw [if_pos big] at hu
    refine ⟨u,?_,?_,tag,stamp⟩
    · rw [if_pos big,List.append_nil];exact g
    · rw [if_pos (yes.mpr (.inl big))];exact hu
  rw [if_neg big] at hu
  rw [if_neg big]
  obtain ⟨v,c,hv,bits,key,sent⟩ := sentinelTest_run e hu tag num stamp
  by_cases early : cutoffW a.input.x = unset
  · rw [if_pos early] at hv
    have no : ¬ clearSlot a.input.x pkt = true := fun q =>
      (Or.resolve_left (yes.mp q) big).1 early
    refine ⟨v,?_,?_,bits,sent⟩
    · rw [if_pos early,List.append_nil];exact g.append c
    · rw [if_neg no];exact hv
  rw [if_neg early] at hv
  rw [if_neg early]
  obtain ⟨t,test,ht,flags,_,time'⟩ := ageTest_run e hv bits key sent
  refine ⟨t,g.append (c.append test),?_,flags,time'⟩
  have iff : clearSlot a.input.x pkt = true ↔ (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat :=
    ⟨fun q => (Or.resolve_left (yes.mp q) big).2,fun q => yes.mpr (.inr ⟨early,q⟩)⟩
  simp only [iff];exact ht

end Quic.DetectLoss.Machine.RISCV64
