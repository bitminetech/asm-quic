import Proofs.QuicHkdfExtractEncoding
import Expected.QuicHkdfExtractRegistered
import Proofs.QuicPut24Contract

namespace Quic.HkdfExtract.Registered
open Quic.Baseline Quic.Put24.Contract

theorem different (a : Addr) (ne : a ≠ 0) (b : BitVec 8) :
    input (fun _ => b) a ≠ input (fun _ => b+1) a := by
  intro eq
  simp only [input,if_neg ne,Option.some.injEq] at eq
  have head := congrArg List.head? eq
  change some (UInt8.ofBitVec b) = some (UInt8.ofBitVec (b+1)) at head
  have bad : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj head)
  bv_omega

theorem samples (m : Model) : Samples m := by
  intro k i b
  dsimp only
  refine ⟨?_,input_valid _ _,input_valid _ _,result_length _ _,?_,?_⟩
  · have src (a : Addr) (fit : a.toNat + 32 ≤ 0x20000) : Source 0x20000 m.depth a := by
      intro _
      refine ⟨by omega,?_⟩
      intro p h l
      unfold within at h l
      change 131072 ≤ p.toNat ∧ _ at l
      omega
    refine ⟨src _ (by simp only [sample];cases k <;> decide),src _ (by simp only [sample];cases i <;> decide),by simp only [sample];decide,by simp only [sample];decide,?_⟩
    intro a h l
    change 131072 ≤ a.toNat ∧ _ at h
    change _ ∧ a.toNat < 69632 + 32 at l
    omega
  · intro hk
    subst k
    exact different 0x11000 (by decide) b
  · intro hi
    subst i
    exact different 0x11021 (by decide) b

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

end Quic.HkdfExtract.Registered
