import Proofs.QuicInitialDeriveRegistered
import Expected.QuicHpCoreRegistered
import Proofs.QuicPut24Contract

namespace Quic.HpCore.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)
open Quic.ExpandLabel (Span)

theorem samples (m : Model) : Samples m := by
  constructor
  · intro i hi
    have small (a : Addr) (fit : a.toNat + 16 ≤ 0x20000) : Span 0x20000 m.depth a 16 := by
      refine ⟨by omega,?_⟩
      intro p h g
      unfold within at h g
      change 131072 ≤ p.toNat ∧ _ at g
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have sep : ∀ a, within (exampleArgs i).mask 16 a →
        ¬within (exampleArgs i).key 16 a ∧ ¬within (exampleArgs i).sample 16 a := by
      intro a hit
      rcases hi with rfl|rfl|rfl|rfl <;> simp [exampleArgs,within] at hit ⊢ <;> omega
    refine ⟨small _ ?_,small _ ?_,small _ ?_,sep,?_,?_,?_⟩
    all_goals rcases hi with rfl|rfl|rfl|rfl <;> decide
  · exact fun key sample => ⟨Quic.HpMask.agreesWithPinned key sample,Quic.HpMask.zeroCtrBlock key sample⟩

theorem implement (m : Model) (geo : PlacementOK m)
    (sites : ∀ slide, Targets m slide)
    (limits : Limits m) (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,sites⟩
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples m⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.HpCore.Registered
