import Proofs.QuicOnFinMemory
import Expected.QuicOnFinRegistered
import Proofs.QuicPut24Contract

namespace Quic.OnFin.Registered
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
  intro n hn k hk aliasing b
  dsimp only
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have len : length (sample aliasing k) = k := by
    have cancel (a b : Address) : a+b-a = b := by rw [BitVec.add_comm,BitVec.add_sub_cancel]
    simp only [length,sample,cancel,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have ok : Buffers 0x20000 m.depth (sample aliasing k) := by
    refine ⟨small 0x10078 32 (by decide),small 0x13001 8 (by decide),
      small 0x10000 8168 (by decide),?_,small _ _ ?_⟩
    · cases aliasing <;> simp [sample,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
    · rw [len]
      cases aliasing <;> simp [sample] <;> omega
  have valid : Valid (inputs (sample aliasing k) n (fun _ => b)) :=
    Quic.FinishedMac.inputs_valid (child (sample aliasing k) 0 0 0) _ hn
  exact ⟨ok,len,valid,different _ _ _,accepts _,wrongLength _,mismatch _⟩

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

end Quic.OnFin.Registered
