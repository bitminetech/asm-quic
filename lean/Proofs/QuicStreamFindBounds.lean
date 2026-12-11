import Expected.QuicStreamFindImages
import Proofs.QuicStreamFindReference
import Proofs.QuicPut24Contract

namespace Quic.StreamFind

open Quic.Baseline
open Quic.Put24.Contract (Profile Event Fits)

def slotReads (base table : Word) (visit : Visit) : List Event :=
  let slot := base + StreamAt.result table visit.index
  ⟨.read, slot + 32, 8⟩ :: if visit.hit then [] else [⟨.read, slot + 24, 8⟩]

def scanWords (state table id : Word) : List Slot → List (Word × Nat)
  | [] => []
  | slot :: tail =>
    let base := state + StreamAt.result table slot.index
    (base + 32,8) :: if slot.id = id then [] else (base + 24,8) :: scanWords state table id tail

def perSlotPCs (profile : Profile) (hit : Bool) : List Nat :=
  let (common, next) := match profile with
    | .linuxX86 | .windowsX86 | .macosX86 => ([13,17,19,26,29,33,37], [39,43])
    | .linuxArm | .windowsArm | .macosArm => ([16,20,24,28,32,36,40], [44,48])
    | .linuxRV => ([16,20,24,26,30,34], [38,42])
  common ++ if hit then [] else next

def entryPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0,7,10]
  | .linuxArm | .windowsArm | .macosArm => [0,4,8,12]
  | .linuxRV => [0,4,8,10,14]

def sentinelPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [13,17]
  | .linuxArm | .windowsArm | .macosArm => [16,20]
  | .linuxRV => [16]

def returnPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [45,48,50]
  | .linuxArm | .windowsArm | .macosArm => [52,56,60]
  | .linuxRV => [44,48,50]

/-- Instruction offsets for the loop's reference path on each sealed image. -/
def pathPCs (profile : Profile) (id : Word) (slots : List Slot) : List Nat :=
  entryPCs profile ++ (visits id slots).flatMap (fun visit => perSlotPCs profile visit.hit) ++
    (if (first id slots).isNone then sentinelPCs profile else []) ++ returnPCs profile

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

def instructions (p : Profile) : List (Nat × Nat) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,7),(7,3),(10,3),(13,4),(17,2),(19,7),(26,3),(29,4),(33,4),
     (37,2),(39,4),(43,2),(45,3),(48,2),(50,1)]
  | .linuxArm | .windowsArm | .macosArm =>
    (List.range 16).map fun i => (4 * i, 4)
  | .linuxRV =>
    [(0,4),(4,4),(8,2),(10,4),(14,2),(16,4),(20,4),(24,2),(26,4),
     (30,4),(34,4),(38,4),(42,2),(44,4),(48,2),(50,2)]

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

structure BufferAddresses where
  state : Word
  head : Word
  query : Word
  output : Word
  stack : Word

def expectedReads (k : BufferAddresses) (profile : Profile)
    (table id : Word) (slots : List Slot) : List (Word × Nat) :=
  [(k.state + 928,8),(k.head,8),(k.query,8)] ++ scanWords k.state table id slots ++
    if profile.stack = 8 then [(k.stack,8)] else []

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

end Quic.StreamFind
