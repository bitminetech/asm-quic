import Proofs.QuicInitialDeriveRegistered
import Expected.QuicUnprotectRegistered
import Proofs.QuicPut24Contract

namespace Quic.Unprotect.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)
open Quic.ExpandLabel (Span)

theorem samples (m : Model) : Samples m := by
  constructor
  · intro off len hi
    have small (a : Addr) (n : Nat) (fit : a.toNat + n ≤ 0x20000) : Span 0x20000 m.depth a n := by
      refine ⟨by omega,?_⟩
      intro p h g
      unfold within at h g
      change 131072 ≤ p.toNat ∧ _ at g
      omega
    refine ⟨small _ _ (by simp [exampleArgs]),small _ _ ?_,small _ _ (by simp [exampleArgs]),by simp [exampleArgs],by simp [exampleArgs],?_,?_⟩
    · change 69632 + len.toNat ≤ 131072;omega
    · intro a hit
      simp [exampleArgs,within] at hit ⊢;omega
    · intro a hit
      simp [exampleArgs,within] at hit ⊢;omega
  · unfold Args.fits;decide +kernel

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

end Quic.Unprotect.Registered
