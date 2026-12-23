import Proofs.QuicInitialDeriveRegistered
import Proofs.QuicInitialInstallMemory
import Expected.QuicInitialInstallRegistered
import Proofs.QuicPut24Contract

namespace Quic.InitialInstall.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)
open Quic.ExpandLabel (Span)

theorem samples (m : Model) : Samples m := by
  constructor
  · intro i hi
    have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
      refine ⟨by omega,?_⟩
      intro p h g
      unfold within at h g
      change 131072 ≤ p.toNat ∧ _ at g
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have sep (i : Nat) (hi : i = 104 ∨ i = 232 ∨ i = 4096) :
        ∀ a, writable (sample i) a → ¬within (sample i).cid 32 a ∧
          ¬within (sample i).pool 60 a ∧ ¬within ((sample i).conn+16) 8 a := by
      intro a hit
      rcases hi with rfl|rfl|rfl <;>
        simp [writable,record,output,sample,Quic.Space.offset,Quic.Space.PacketNumberSpace.index,Quic.HkdfExtract.atByte,within] at hit ⊢ <;> omega
    exact ⟨show (0x10000 : Addr).toNat + 840 ≤ 2^64 by decide,
      small 0x10010 8 (by decide),small 0x10158 496 (by decide),
      small (sample i).cid 32 (by rcases hi with rfl|rfl|rfl <;> decide),small 0x12000 60 (by decide),sep i hi⟩
  · intro n hn b r hr
    exact ⟨⟨hr,Nat.le_trans (Nat.le_of_eq (Quic.InitialDerive.inputSize Quic.InitialDerive.Registered.sample n (fun _ => b))) hn⟩,
      Quic.InitialDerive.Registered.different _ _ _,size _,installed _⟩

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

end Quic.InitialInstall.Registered
