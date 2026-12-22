import Proofs.QuicFinishedMacMemory
import Expected.QuicFinishedMacRegistered
import Proofs.QuicPut24Contract

namespace Quic.FinishedMac.Registered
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

theorem samples (m : Model) (limits : Limits m) : Samples m := by
  intro n hn aliasing b
  dsimp only
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have bound := limits.1
  have off := limits.2.2.1
  have ok : Buffers 0x20000 m.depth (sample m.keyOffset aliasing) := by
    have sub (i : Nat) (hi : i+32 ≤ m.depth) (a : Addr)
        (h : within (BitVec.ofNat 64 (0x20000+i)) 32 a) : within 0x20000 m.depth a := by
      simp [within,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 131072+i < 2^64 by omega)] at h ⊢
      omega
    refine ⟨small 0x10058 32 (by decide),small 0x13001 8 (by decide),small 0x10000 8168 (by decide),
      small _ 32 ?_,?_,sub m.keyOffset (by omega),?_⟩
    · cases aliasing <;> simp [sample]
    · intro a h
      cases aliasing <;> simp [sample,within] at h ⊢ <;> omega
    · simp only [sample,Nat.add_assoc]
      exact sub (m.keyOffset+56) (by omega)
  exact ⟨ok,inputs_valid _ _ hn,(sizes _).1,(sizes _).2,different _ _ _⟩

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
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples m limits⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.FinishedMac.Registered
