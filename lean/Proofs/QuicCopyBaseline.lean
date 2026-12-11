import Expected.QuicCopyBaseline
import Proofs.QuicCopyReference

namespace Quic.Copy.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem withinAddress (r : Region) (offset width : Nat) (valid : r.Valid) (fits : offset + width ≤ r.size) :
    offset < r.size → InsideAccess r (address r.base offset) width := by
  intro inside
  have h := address_toNat r.base offset (by unfold Region.Valid at valid; omega)
  unfold InsideAccess
  rw [h]
  omega

theorem containsAddress (r : Region) (offset : Nat) (valid : r.Valid) (inside : offset < r.size) :
    r.Contains (address r.base offset) := by
  have h := address_toNat r.base offset (by unfold Region.Valid at valid; omega)
  unfold Region.Contains
  rw [h]
  omega

theorem permitsBase (base : Address) (width : Nat) : InsideAccess (region base width) base width := by
  simp [InsideAccess, region]

theorem ordinaryActions (ordinary : List Address) (trace : List Access)
    (every : ∀ e ∈ trace, e.pc ∈ ordinary) : InternalActions ordinary trace = [] := by
  induction trace with
  | nil => rfl
  | cons e tail ih =>
    simp only [InternalActions, List.filterMap_cons, if_pos (every e (by simp))]
    exact ih fun f h => every f (List.mem_cons_of_mem _ h)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : CopyResult m) (abi : Returned m) (bounds : Bounded m)
    (footprint : TraceFootprint m) (interaction : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc, BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.after t = m.before s := by
    intro l s t entry run failure
    exact (failure (status l s t entry run)).elim
  have publicTrace : PublicTrace m := fun _ _ _ _ _ _ same => congrArg m.trace same
  have time : PublicTiming m := fun charge _ _ _ _ _ _ same =>
    congrArg (fun p => ((m.trace p).map charge).sum) same
  exact ⟨status, status, output, output, rollback, rollback, footprint, ⟨footprint, interaction⟩,
    ⟨bounds, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨loading, abi⟩, ⟨footprint, interaction⟩, interaction, bounds, ⟨bounds, interaction⟩,
    output, publicTrace, publicTrace, time, output, time, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.Copy.Registered
