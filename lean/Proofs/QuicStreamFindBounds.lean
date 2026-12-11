import Expected.QuicStreamFindImages
import Proofs.QuicStreamFindReference

namespace Quic.StreamFind

open Quic.Baseline
open Quic.Put24.Contract (Profile Event Fits)

def slotReads (base table : Word) (visit : Visit) : List Event :=
  let slot := base + StreamAt.result table visit.index
  ⟨.read, slot + 32, 8⟩ :: if visit.hit then [] else [⟨.read, slot + 24, 8⟩]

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

end Quic.StreamFind
