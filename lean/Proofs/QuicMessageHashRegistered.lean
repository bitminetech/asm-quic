import Expected.QuicMessageHashRegistered
import Proofs.QuicTlsHashRegistered
import Proofs.QuicMessageHashMemory
import Proofs.QuicPut24Contract

namespace Quic.MessageHash.Registered
open Quic.Baseline Quic.Put24.Contract

theorem inputs : Inputs := by
  refine ⟨Quic.TlsHash.Registered.inputs,?_⟩
  intro data _
  simp [lengthWord]

theorem implement (m : Model) (geo : Geometry m)
    (child : ∀ slide, m.destination ((linkMap m.child.profile).entry + slide) = (Quic.TlsHash.Registered.linked m.child.profile).entry + slide)
    (fits : ∀ base s, m.entry base s → m.count s ≤ 7440)
    (bound : ∀ n, n ≤ 7440 → m.budget n ≤ 610000)
    (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,child⟩
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have limits : Limits m := by
    intro base s e
    have n := fits base s e
    exact ⟨n,by omega,bound _ n⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,inputs⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.MessageHash.Registered
