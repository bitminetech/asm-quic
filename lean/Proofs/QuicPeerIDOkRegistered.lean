import Proofs.QuicPeerIDOkMemory
import Expected.QuicPeerIDOkRegistered
import Proofs.QuicPut24Contract

namespace Quic.PeerIDOk.Registered
open Quic.Baseline Quic.Put24.Contract

theorem inputs : Inputs := by
  refine ⟨fun _ => 0,fun _ => 255,?_⟩
  intro n hn k hk
  dsimp only
  have differs (a : Address) (i : Nat) (hi : 0 < i) :
      collect (fun _ => 0) a i ≠ collect (fun _ => 255) a i := by
    cases i with
    | zero => omega
    | succ i =>
      rw [collect_cons,collect_cons]
      exact fun h => (by decide : UInt8.ofBitVec 0 ≠ UInt8.ofBitVec 255) (List.cons.inj h).1
  have fit := id_length (collect (fun _ => 0) 0x10140 n)
  simp only [collect,List.length_map,List.length_range,idSize] at fit
  split at fit <;>
    refine ⟨differs _ _,differs _ _,?_,by simp [reference],?_⟩
  all_goals simp only [collect,reference] <;> first | omega | rw [if_neg (by intro eq;rw [eq] at fit;simp at fit <;> omega)]

theorem implement (m : Model) (geo : Geometry m)
    (nested : ∀ slide, m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide)
    (copy : ∀ slide, m.copyAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).copyEntry + slide)
    (compare : ∀ slide, m.compareAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).compareEntry + slide)
    (tail : ∀ slide, m.equalAt ((linkMap m.profile).entry + slide) = tailEntry m.profile + slide)
    (limits : Limits m)
    (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,nested,copy,compare,tail⟩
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

end Quic.PeerIDOk.Registered
