import Proofs.QuicFinMessageMemory
import Expected.QuicFinMessageRegistered
import Proofs.QuicPut24Contract

namespace Quic.FinMessage.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

open Quic.ExpandLabel (Span collect_size)

theorem different (p : Args) (n : Nat) (b : BitVec 8) :
    inputs p n (fun _ => b) ≠ inputs p n (fun _ => b+1) := by
  intro eq
  have head := congrArg (fun x : Input => x.secret.head?) eq
  change some (UInt8.ofBitVec b) = some (UInt8.ofBitVec (b+1)) at head
  have bad : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj head)
  bv_omega

theorem samples (m : Model) : Samples m := by
  intro n hn aliasing b
  dsimp only
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have ok : Buffers 0x20000 m.depth (sample aliasing) := by
    refine ⟨small _ 32 ?_,small 0x13001 8 (by decide),small 0x10000 8168 (by decide),small 0x14004 36 (by decide),
      by cases aliasing <;> decide,?_,?_,?_⟩
    · cases aliasing <;> decide
    all_goals
      intro a h
      cases aliasing <;> simp [sample,within] at h ⊢ <;> omega
  have valid : Valid (inputs (sample aliasing) n (fun _ => b)) :=
    Quic.FinishedMac.inputs_valid (child (sample aliasing) 0 0) _ hn
  exact ⟨ok,by cases aliasing <;> decide,valid,(sizes _).1,(sizes _).2,different _ _ _⟩

theorem implement (m : Model) (geo : PlacementOK m)
    (sites : ∀ slide, Targets m (linkMap m.profile) slide)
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

end Quic.FinMessage.Registered
