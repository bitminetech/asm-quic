import Proofs.QuicExpandLabelEncoding
import Expected.QuicExpandLabelRegistered
import Proofs.QuicPut24Contract

namespace Quic.ExpandLabel.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

theorem different (p : Args) (b : BitVec 8) :
    input p (fun _ => b) ≠ input p (fun _ => b+1) := by
  intro eq
  have head := congrArg (fun x : Input => x.secret.head?) eq
  change some (UInt8.ofBitVec b) = some (UInt8.ofBitVec (b+1)) at head
  have bad : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj head)
  bv_omega

theorem samples (m : Model) : Samples m := by
  intro l hl c hc n hn b
  dsimp only
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have len : (sample l c n).length.toNat = n := by
    simp only [sample,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have ok : Buffers 0x20000 m.depth (sample l c n) := by
    unfold sample
    refine ⟨?_,?_,?_,small 0x11000 32 (by decide),small _ _ ?_,small _ _ ?_,small _ _ ?_⟩
    all_goals simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show l < 2^64 by omega),Nat.mod_eq_of_lt (show c < 2^64 by omega)]
    all_goals first | omega | split <;> simp <;> omega
  exact ⟨ok,ok.valid,(resultLength _).trans len,different _ _⟩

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

end Quic.ExpandLabel.Registered
