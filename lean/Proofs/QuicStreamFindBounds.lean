import Expected.QuicStreamFindImages
import Proofs.QuicStreamFindReference
import Proofs.QuicPut24Contract

namespace Quic.StreamFind

open Quic.Baseline
open Quic.Put24.Contract (Profile Event Fits)

private theorem perSlot_bound (p : Profile) (hit : Bool) :
    (perSlotPCs p hit).length ≤ 9 := by
  cases p <;> cases hit <;> decide

private theorem flat_bound (p : Profile) (seen : List Visit) :
    (seen.flatMap (fun visit => perSlotPCs p visit.hit)).length ≤ 9 * seen.length := by
  induction seen with
  | nil => simp
  | cons v tail ih =>
    have one := perSlot_bound p v.hit
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem path_bound (p : Profile) (id : Word) (slots : List Slot) :
    (pathPCs p id slots).length ≤ 9 * slots.length + 10 := by
  have strideBounds := flat_bound p (visits id slots)
  have lengthBounds := visits_bound id slots
  have a : (entryPCs p).length ≤ 5 := by cases p <;> decide
  have b : (sentinelPCs p).length ≤ 2 := by cases p <;> decide
  have c : (returnPCs p).length ≤ 3 := by cases p <;> decide
  unfold pathPCs
  simp only [List.length_append]
  split <;> simp_all <;> omega

theorem image_instruction_bounds (p : Profile) :
    ∀ site ∈ instructions p, site.1 + site.2 ≤ (image p).length := by
  cases p <;> decide

theorem slot_reads_fit (base table : Word) (visit : Visit)
    (layout : StreamAt.Layout table visit.index) (sameBase : layout.stateBase = base) :
    ∀ e ∈ slotReads base table visit, Fits ⟨base, layout.stateSize⟩ e := by
  intro e member
  subst base
  simp only [slotReads, List.mem_cons] at member
  rcases member with rfl | tail
  · exact field_fits layout 32 (by decide)
  · cases h : visit.hit <;> simp [h] at tail
    subst e
    exact field_fits layout 24 (by decide)

theorem scanWords_fit {storage : Table} {n : Nat} {slots : List Slot}
    (linked : Links storage n slots) (base table id : Word) (size : Nat)
    (layout : ∀ index : Word, index.toNat < n → ∃ layout : StreamAt.Layout table index,
      layout.stateBase = base ∧ layout.stateSize = size) :
    ∀ e ∈ scanWords base table id slots, Fits ⟨base,size⟩ ⟨.read,e.1,e.2⟩ := by
  intro e member
  induction linked with
  | empty => cases member
  | @cons slot tail bound sentinel agrees advances rest ih =>
    have address := layout slot.index bound
    obtain ⟨l, rfl, rfl⟩ := address
    by_cases hit : slot.id = id
    · simp only [scanWords, hit, if_true, List.mem_singleton] at member
      subst e
      exact field_fits l 32 (by decide)
    · simp only [scanWords, hit, if_false, List.mem_cons] at member
      rcases member with rfl | rfl | later
      · exact field_fits l 32 (by decide)
      · exact field_fits l 24 (by decide)
      · exact ih later

theorem expectedReads_fit {storage : Table} {n : Nat} {slots : List Slot}
    (linked : Links storage n slots) (k : BufferAddresses) (p : Profile) (table id : Word)
    (stateSize : Nat)
    (layout : ∀ index : Word, index.toNat < n → ∃ layout : StreamAt.Layout table index,
      layout.stateBase = k.state ∧ layout.stateSize = stateSize)
    (stateExtent : (Region.mk k.state stateSize).Valid) (metadata : 936 ≤ stateSize)
    (headExtent : (Region.mk k.head 8).Valid) (queryExtent : (Region.mk k.query 8).Valid)
    (stackExtent : p.stack = 8 → (Region.mk k.stack 8).Valid) :
    ∀ r ∈ expectedReads k p table id slots, let event : Event := ⟨.read,r.1,r.2⟩
      (Fits ⟨k.state,stateSize⟩ event ∨ Fits ⟨k.head,8⟩ event ∨
        Fits ⟨k.query,8⟩ event ∨ Fits ⟨k.stack,p.stack⟩ event) ∧
      r.1.toNat + r.2 ≤ 2 ^ 64 := by
  intro r member
  simp only [expectedReads, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with ((rfl | rfl | rfl) | scan) | stack
  · have state := Quic.Put24.Contract.offset_fits _ _ 928 8 (kind := .read) stateExtent metadata (by decide)
    refine ⟨Or.inl state, ?_⟩
    simp only [Fits, Region.Valid] at state stateExtent
    exact Nat.le_trans state.2 stateExtent
  · exact ⟨Or.inr (Or.inl (by simp [Fits])), headExtent⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (by simp [Fits]))), queryExtent⟩
  · have state := scanWords_fit linked k.state table id stateSize layout r scan
    refine ⟨Or.inl state, ?_⟩
    simp only [Fits, Region.Valid] at state stateExtent
    exact Nat.le_trans state.2 stateExtent
  · split at stack
    · rename_i eight
      simp only [List.mem_singleton] at stack
      subst r
      exact ⟨Or.inr (Or.inr (Or.inr (by simp [Fits,eight]))), stackExtent eight⟩
    · cases stack

theorem path_in_text (p : Profile) (id : Word) (slots : List Slot) :
    ∀ offset ∈ pathPCs p id slots, offset < (fetchImage p).length := by
  intro offset member
  simp only [pathPCs, List.mem_append, List.mem_flatMap] at member
  have each {xs : List Nat} (all : xs.all (fun off => decide (off < (fetchImage p).length)) = true)
      (present : offset ∈ xs) : offset < (fetchImage p).length :=
    of_decide_eq_true (List.all_eq_true.mp all offset present)
  rcases member with ((entry | ⟨v, _, body⟩) | sentinel) | exit
  · exact each (by cases p <;> decide) entry
  · exact each (by cases p <;> cases v.hit <;> decide) body
  · split at sentinel
    · exact each (by cases p <;> decide) sentinel
    · cases sentinel
  · exact each (by cases p <;> decide) exit

end Quic.StreamFind
