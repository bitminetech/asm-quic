import Proofs.QuicCidPutReference

namespace Quic.CidPut.Contract

open Quic.Baseline
open Quic.Copy (address)
open Quic.Put24.Contract (Profile LoadPreserved)

theorem fitsAt {base : Address} {n index width : Nat}
    (valid : (region base n).Valid) (nonempty : 0 < width) (bound : index + width ≤ n) :
    InsideAccess (region base n) (address base index) width := by
  change base.toNat + n ≤ 2^64 at valid
  change base.toNat ≤ (address base index).toNat ∧
    (address base index).toNat + width ≤ base.toNat + n
  rw [Quic.Copy.address_toNat _ _ (by omega)]
  omega

theorem fitsBase {base : Address} {n width : Nat} (bound : width ≤ n) :
    InsideAccess (region base n) base width := by
  exact ⟨Nat.le_refl _, Nat.add_le_add_left bound _⟩

theorem loading (profile : Profile) : LoadPreserved profile := by
  intro l
  rw [l.callIdentity, l.entryIdentity]
  calc
    _ = (l.linkedCall + l.displacement) + l.slide := by bv_omega
    _ = _ := by rw [l.linkedTarget]

theorem equalOf {profile : Profile} {m : Model profile}
    (status : Results m fun _ _ t => m.status t = 0)
    (record : RecordResult m) (footprint : TraceFootprint m) (returned : Returned m)
    (bounded : Bounded m) (interaction : Interaction m) : Equal (requirements m) := by
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.after t = m.before s :=
    fun load s t e r bad => False.elim (bad (status load s t e r))
  have tracePublic : PublicTrace m := fun _ _ _ _ _ _ same => congrArg m.trace same
  have timing : PublicTiming m := fun charge _ _ _ _ _ _ same =>
    congrArg (fun k => ((m.trace k).map charge).sum) same
  exact ⟨status, status, record, record, rollback, rollback, footprint, ⟨footprint, interaction⟩,
    ⟨bounded, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨loading profile, returned⟩, ⟨footprint, interaction⟩, interaction, bounded,
    ⟨bounded, interaction⟩, record, tracePublic, tracePublic, timing, record, timing, interaction,
    ⟨rollback, interaction⟩, interaction, interaction⟩

end Quic.CidPut.Contract
