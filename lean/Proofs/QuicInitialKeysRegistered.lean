import Proofs.QuicInitialDeriveRegistered
import Proofs.QuicInitialKeysMemory
import Expected.QuicInitialKeysRegistered
import Proofs.QuicPut24Contract

namespace Quic.InitialKeys.Registered
open Quic.Baseline Quic.Put24.Contract

theorem samples (m : Model) : Samples m := by
  refine ⟨Quic.InitialDerive.Registered.sampleValid _,?_⟩
  intro len b
  dsimp only
  refine ⟨Quic.InitialDerive.inputSize _ _ _,Quic.InitialDerive.Registered.different _ _ _ (by decide),
    fun ok => ⟨?_,?_⟩,fun bad => invalid bad _⟩
  · rw [valid ok]
  · rw [size,if_pos ok]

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

end Quic.InitialKeys.Registered
