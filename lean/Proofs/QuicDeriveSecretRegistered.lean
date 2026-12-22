import Proofs.QuicDeriveSecretMemory
import Expected.QuicDeriveSecretRegistered
import Proofs.QuicPut24Contract

namespace Quic.DeriveSecret.Registered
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
  intro l hl n hn server b
  dsimp only
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have le : (BitVec.ofNat 64 l).toNat = l := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ok : Buffers 0x20000 m.depth (sample l server) := by
    constructor
    · unfold sample expandArgs
      refine ⟨?_,by change 32 ≤ _;omega,by change 32 ≤ _;omega,small 0x10058 32 (by decide),
        small _ _ ?_,small (0x10000 + 616) 32 (by decide),small _ 32 ?_⟩
      · exact Nat.le_trans (Nat.le_of_eq le) hl
      · change (if l = 0 then (0 : Addr) else 0x13001).toNat + (BitVec.ofNat 64 l).toNat ≤ _
        rw [le]
        split <;> simp <;> omega
      · change (if server then (0x10098 : Addr) else 0x10078).toNat + 32 ≤ _
        cases server <;> decide
    · intro a h
      cases server <;> by_cases z : l = 0 <;>
        simp [sample,within,le,z] at h ⊢ <;> omega
  have admitted : Admitted (inputs (sample l server) n (fun _ => b)) := by
    simp [Admitted,inputs,sample,le,hl,Quic.MessageHash.payload,Quic.MessageHash.collect,hn]
  exact ⟨ok,admitted,(sizes _).1,(sizes _).2,different _ _ _⟩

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

end Quic.DeriveSecret.Registered
