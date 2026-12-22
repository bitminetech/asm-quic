import Proofs.QuicSendVNMemory
import Expected.QuicSendVNRegistered
import Proofs.QuicPut24Contract

namespace Quic.SendVN.Registered
open Quic.Baseline Quic.Put24.Contract

theorem samples : Inputs := by
  intro d hd s hs b
  dsimp only
  let n := actionSize d s
  let x := sample b d s n
  let y := sample b d s (n-1)
  have adm (k : Nat) : Admitted (sample b d s k) := by
    simp [Admitted,sample,hd,hs]
  have sz (k : Nat) : (request (sample b d s k)).size = n := by simp [request,sample,n]
  have pos : 80 ≤ n := by unfold n actionSize packetSize;omega
  have yes : Fits x := by unfold Fits x;rw [sz];simp [sample]
  have no : ¬ Fits y := by unfold Fits y;rw [sz];simp [sample];omega
  have eq := (bounded (x:=x) (adm n)).2.2.1
  have count : (reference x).count = n := by
    rw [accepted yes];change 0+(request x).size = n
    rw [Nat.zero_add];exact sz n
  refine ⟨adm _,adm _,count,?_,?_,declined no,?_⟩
  · change (reference x).appended.length = n
    rw [count] at eq
    simpa [x,sample] using eq.symm
  · change (reference x).counter = 0
    rw [accepted yes];change (0xffffffffffffffff : BitVec 64) + 1 = 0;decide
  · intro same
    have eqb : b = b+1 := List.cons.inj same |>.1
    have eq := congrArg UInt8.toBitVec eqb
    change b.toBitVec = b.toBitVec + 1#8 at eq
    bv_omega

theorem actionLoad (p : Profile) (a b : Address)
    (ha : a = Quic.Action.Registered.linkedEntry p) (hb : b ∈ Quic.Action.Registered.linkedCalls p) :
    ActionLink p a b := by
  have zero (a : Address) : (a.toNat : Int) = (a.toNat : Int) + (0 : Address).toInt := by
    rw [show (0 : Address).toInt = 0 from rfl,Int.add_zero]
  exact ⟨⟨a,b,0,a,b,by simp,by simp,by simp,fun _ => rfl,zero _,zero _,a-b,by bv_omega⟩,
    rfl,rfl,ha,hb⟩

theorem implement (m : Model) (geo : PlacementOK m)
    (nested : ∀ slide, m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide)
    (copy : ∀ slide, m.copyAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).copyEntry + slide)
    (random : ∀ slide, m.randomAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).randomEntry + slide)
    (action : ∀ slide, m.actionAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).actionEntry + slide)
    (limits : Limits m)
    (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := by
    refine ⟨direct_target_after_slide _,nested,copy,random,action,?_⟩
    have ha := action 0
    simp at ha
    obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,_⟩ := geo
    exact actionLoad _ _ _ (ha.trans a) (c ▸ b)
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.SendVN.Registered
