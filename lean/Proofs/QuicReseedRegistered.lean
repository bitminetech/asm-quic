import Expected.QuicReseedRegistered
import Proofs.QuicPut24Contract

namespace Quic.Reseed.Registered
open Quic.Baseline Quic.Put24.Contract

theorem inputs : Inputs := by
  refine ⟨fun _ => 0, fun _ => 1, ?_⟩
  decide +kernel

theorem implement (m : Model) (geo : Geometry m)
    (nested : ∀ slide, m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide)
    (limits : Limits m)
    (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,nested⟩
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,inputs⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.Reseed.Registered
