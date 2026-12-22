import Proofs.QuicFrameAckExampleState
import Proofs.QuicFrameAckCosts

namespace Quic.FrameAck.Registered.Example

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.OnLossTimer.Registered (timer_slots publicSlots)
open Quic.OnAck.Registered (Batch Ranges largest TimerAgrees timing measured historyBase trailer)

set_option maxRecDepth 50000
set_option maxHeartbeats 580000

variable {p : Profile} {j : Mode} {m t : Bytes}

theorem sharedWord (left : Same p j false m) (right : Same p j true t)
    (i : Nat) (fit : i+8 ≤ 8192) (away : i+8 ≤ 1504 ∨ 1505 ≤ i) :
    wordAt m ((layout p).arena + BitVec.ofNat 64 i) =
      wordAt t ((layout p).arena + BitVec.ofNat 64 i) := by
  rw [left.word i fit,right.word i fit]
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro k hk
  have pos := Quic.HeapAlloc.Registered.offset_nat (geometry p).state fit (by decide)
  change ((layout p).arena + BitVec.ofNat 64 i).toNat = (layout p).arena.toNat + i at pos
  rw [pos]
  change data j false (0x1000000 + i + k - 0x1000000) =
    data j true (0x1000000 + i + k - 0x1000000)
  have low : i+k ≠ 1504 := by omega
  have high : ¬ 0x5008 ≤ i+k := by omega
  rw [show 0x1000000 + i + k - 0x1000000 = i+k by omega]
  simp only [data,if_neg low,high,false_and]

theorem sharedTimer (left : Same p j false m) (right : Same p j true t) :
    TimerAgrees (child p) m t := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|slot
  · exact sharedWord left right 208 (by decide) (by decide)
  rw [timer_slots] at slot
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp slot
  have fit : 1480+i+8 ≤ 8192 ∧ (1480+i+8 ≤ 1504 ∨ 1505 ≤ 1480+i) :=
    (show ∀ n ∈ publicSlots,
      1480+n+8 ≤ 8192 ∧ (1480+n+8 ≤ 1504 ∨ 1505 ≤ 1480+n) from by decide +kernel) _ mem
  have h := sharedWord left right _ fit.1 fit.2
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact h

theorem shared (p : Profile) (j : Mode) :
    Shared p (layout p) (child p) (pkt j) (batch j) (mem j false) (mem j true)
      OnAck.Registered.Example.detector OnAck.Registered.Example.detector := by
  intro n q _ m t a b
  have left : Same p j false m := a.state
  have right : Same p j true t := b.state
  have rs := (a.valid.2 a.nonempty).pairs
  have rt := (b.valid.2 b.nonempty).pairs
  have first := left.choice rs
  have second := right.choice rt
  have high : largest (child p) m = largest (child p) t := by
    simp only [batch] at rs rt
    by_cases h : j = .multiple
    · simp only [if_pos h] at rs rt
      exact BitVec.eq_of_toNat_eq (rs.first.2.trans rt.first.2.symm)
    · simp only [if_neg h] at rs rt
      exact BitVec.eq_of_toNat_eq (rs.first.2.trans rt.first.2.symm)
  have update : (batch j).updated (child p) m = m := by rw [Batch.updated,first];rfl
  have update' : (batch j).updated (child p) t = t := by rw [Batch.updated,second];rfl
  have loc : trailer (child p) m = (child p).arena := by
    rw [trailer,left.fields.2.1,left.fields.2.2.1];rfl
  have loc' : trailer (child p) t = (child p).arena := by
    rw [trailer,right.fields.2.1,right.fields.2.2.1];rfl
  refine ⟨first.trans second.symm,high,?_,?_,?_,?_,?_,?_⟩
  · rw [update,update',left.fields.2.1,right.fields.2.1]
  · rw [update,update',loc,loc']
  · rw [update,update',historyBase,historyBase,loc,loc']
    exact congrArg ((child p).arena + ·) (sharedWord left right 0 (by decide) (by decide))
  · rw [update,update',high]
  · intro i row _ _ _ _ no;cases i <;> cases no
  · intro u v h k
    have eq : u = m := by
      cases h;rw [Batch.marked,update];rfl
    have eq' : v = t := by
      cases k;rw [Batch.marked,update'];rfl
    have ev : (batch j).evidence (child p) m = ⟨0,none⟩ := by
      rw [Batch.evidence,first];rfl
    rw [eq,eq',ev]
    have skip (v : Address) : timing ⟨0,none⟩ v = .skip := by
      unfold timing;exact if_pos (by decide)
    refine ⟨(skip _).trans (skip _).symm,?_,?_,?_,?_⟩
    · intro d h;rw [skip] at h;cases h
    · intro _
      unfold measured
      rw [skip,skip]
      exact sharedTimer left right
    · intro h;exact (h (by decide)).elim
    · intro h;exact (h (by decide)).elim

end Quic.FrameAck.Registered.Example
