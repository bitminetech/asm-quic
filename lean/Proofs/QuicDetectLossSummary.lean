import Expected.QuicDetectLossBatch
import Expected.QuicPersistentCongestionLinked
import Proofs.QuicDetectLossPrefix

namespace Quic.DetectLoss

open Quic.PersistentCongestion (maximumSpan interval interrupts)
open Quic.PersistentCongestion.Linked (ExactSummary)

private theorem max_witness (xs : List Nat) :
    (∀ x ∈ xs, x ≤ xs.foldr max 0) ∧ (xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    constructor
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih.1 y m) (Nat.le_max_right _ _)
    · by_cases h : xs.foldr max 0 ≤ x
      · rw [Nat.max_eq_left h]
        exact Or.inr List.mem_cons_self
      · rw [Nat.max_eq_right (by omega)]
        exact ih.2.imp_right (List.mem_cons_of_mem _)

private theorem span_witness (first : Word) (ps : List PersistentCongestion.Packet) :
    (∀ a ∈ ps, ∀ b ∈ ps, interval first ps a b = true →
      b.sent.toNat - a.sent.toNat ≤ maximumSpan first ps) ∧
    (maximumSpan first ps = 0 ∨ ∃ a ∈ ps, ∃ b ∈ ps,
      interval first ps a b = true ∧ maximumSpan first ps = b.sent.toNat - a.sent.toNat) := by
  let spans := ps.flatMap fun a => ps.filterMap fun b =>
    if interval first ps a b then some (b.sent.toNat - a.sent.toNat) else none
  obtain ⟨upper,attained⟩ := max_witness spans
  constructor
  · intro a ma b mb yes
    exact upper _ (List.mem_flatMap.mpr ⟨a,ma,List.mem_filterMap.mpr ⟨b,mb,by simp [yes]⟩⟩)
  · rcases attained with h | h
    · exact Or.inl h
    · obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp h
      obtain ⟨b,mb,e⟩ := List.mem_filterMap.mp m
      split at e
      · exact Or.inr ⟨a,ma,b,mb,by assumption,(Option.some.inj e).symm⟩
      · contradiction

variable {history : List HistoryEntry} {lost : List Packet}

private theorem barriers (a b : PersistentCongestion.Packet)
    (fits : ∀ p ∈ history, p.timeSent < 2^64) :
    (batch history lost).any (interrupts a b) =
      hasInteriorAck history a.sent.toNat b.sent.toNat := by
  apply Bool.eq_iff_iff.mpr
  simp only [batch,List.any_eq_true,List.mem_append,List.mem_map,List.mem_filter,hasInteriorAck]
  constructor
  · rintro ⟨p,(⟨q,_,rfl⟩ | ⟨q,⟨mem,ack⟩,rfl⟩),hit⟩
    · simp [interrupts,lostPacket] at hit
    · exact ⟨q,mem,by simpa only [interrupts,ackPacket,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (fits q mem)] using hit⟩
  · rintro ⟨p,mem,hit⟩
    exact ⟨ackPacket p,Or.inr ⟨p,⟨mem,(Bool.and_eq_true_iff.mp hit).1⟩,rfl⟩,by
      simpa only [interrupts,ackPacket,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits p mem)] using hit⟩

private def points (first : Nat) (lost : List Packet) : List Nat :=
  (lost.filter fun p => p.ackEliciting && decide (first < p.timeSent)).map Packet.timeSent

private theorem endpoint {first t : Nat} (hf : first < 2^64)
    (fits : ∀ p ∈ lost, p.timeSent < 2^64) :
    t ∈ points first lost ↔ ∃ p ∈ batch history lost,
      PersistentCongestion.eligible (BitVec.ofNat 64 first) p = true ∧ p.sent.toNat = t := by
  simp only [points,List.mem_map,List.mem_filter,batch,List.mem_append]
  constructor
  · rintro ⟨p,⟨mem,yes⟩,rfl⟩
    refine ⟨lostPacket p,Or.inl ⟨p,mem,rfl⟩,?_⟩
    simp only [PersistentCongestion.eligible,lostPacket,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt (fits p mem)]
    simp at yes ⊢
    exact ⟨yes.2,yes.1⟩
  · rintro ⟨p,(⟨q,mem,rfl⟩ | ⟨q,_,rfl⟩),yes,eq⟩
    · simp only [PersistentCongestion.eligible,lostPacket,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt (fits q mem),Bool.and_eq_true_iff] at yes eq
      exact ⟨q,⟨mem,Bool.and_eq_true_iff.mpr ⟨yes.1.2,yes.1.1⟩⟩,eq⟩
    · simp [PersistentCongestion.eligible,ackPacket] at yes

theorem batch_summary (first : Option Nat) (sample : ∀ t, first = some t → t < 2^64)
    (acks : ∀ p ∈ history, p.timeSent < 2^64) (times : ∀ p ∈ lost, p.timeSent < 2^64) :
    persistentCongestionSpan first history lost =
      maximumSpan (firstSample first) (batch history lost) := by
  obtain ⟨upper,attained⟩ := span_witness (firstSample first) (batch history lost)
  cases first with
  | none =>
    rcases attained with zero | ⟨a,_,b,_,ok,_⟩
    · exact zero.symm
    · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp ok).1).1).1
      have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      change 18446744073709551615 < a.sent.toNat at lt
      have := a.sent.isLt
      omega
  | some t =>
    have ep := fun u => endpoint (history := history) (t := u) (sample t rfl) times
    refine persistentSpanOfMaximum t history lost _ (points t lost) rfl ?_ ?_
    · intro low ml high mh clear
      obtain ⟨a,ma,ea,rfl⟩ := (ep low).mp ml
      obtain ⟨b,mb,eb,rfl⟩ := (ep high).mp mh
      apply upper a ma b mb
      simp only [interval,firstSample,ea,eb,barriers a b acks,clear]
      rfl
    · rcases attained with zero | ⟨a,ma,b,mb,ok,eq⟩
      · exact Or.inl zero
      · simp only [interval,Bool.and_eq_true_iff,Bool.not_eq_true',barriers a b acks] at ok
        exact Or.inr ⟨_,(ep _).mpr ⟨a,ma,ok.1.1,rfl⟩,_,(ep _).mpr ⟨b,mb,ok.1.2,rfl⟩,
          ok.2,eq.symm⟩

/-- Discharge the producer obligation of quic_persistent_congestion directly
from the detector's running maximum at the last occupied slot. -/
theorem cursor_summary (input : Expected.Input) (st : PersistentCongestion.RecoveryState)
    (span : Word) (first : st.firstRTT = firstSample input.firstRTT)
    (sample : ∀ t, input.firstRTT = some t → t < 2^64)
    (acks : ∀ p ∈ input.history, p.timeSent < 2^64)
    (times : ∀ p ∈ input.occupied.filterMap Expected.Slot.live, p.timeSent < 2^64)
    (history : input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (live : (input.occupied.filterMap Expected.Slot.live).Pairwise
      (fun a b => a.timeSent ≤ b.timeSent))
    (value : span.toNat = bestSpan (prefixCursor input input.occupied.length).2) :
    ExactSummary st (batch input.history (scanResult input).lost) span := by
  unfold ExactSummary
  rw [first,value,cursor_complete input history live]
  apply batch_summary _ sample acks
  intro p hp
  unfold scanResult detectAndRemove at hp
  cases h : input.largestAcked with
  | none => simp [h] at hp
  | some largest =>
    rw [h] at hp
    exact times p (List.mem_filter.mp (List.mem_filter.mp hp).1).1

theorem batch_span_fits (first : Word) (ps : List PersistentCongestion.Packet) :
    maximumSpan first ps < 2^64 := by
  rcases (span_witness first ps).2 with zero | ⟨a,_,b,_,_,span⟩
  · rw [zero];decide
  · rw [span]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.sent.isLt

end Quic.DetectLoss
