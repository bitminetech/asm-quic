import Proofs.QuicDeriveKeysMemory
import Expected.QuicDeriveKeysRegistered
import Proofs.QuicPut24Contract

namespace Quic.DeriveKeys.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

open Quic.ExpandLabel (Span collect_size)

theorem samples (m : Model) (geo : PlacementOK m) : Samples m := by
  intro b
  have far : 0x20000 + m.depth ≤ (sample m).pool.toNat := geo.1
  have fit : (sample m).pool.toNat + 22 ≤ 2^64 := geo.2.1
  have small (a : Addr) (k : Nat) (h : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p w g
    unfold within at w g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  refine ⟨⟨small 0x10000 32 (by decide),small 0x10100 48 (by decide),⟨fit,?_⟩,?_⟩,?_,
    collect_size _ _ _,length _,?_⟩
  · intro a w g
    unfold within at w g
    change _ ∧ a.toNat < 131072 + m.depth at g
    omega
  · intro a w
    change within 0x10100 48 a at w
    change ¬within 0x10000 32 a ∧ ¬within (sample m).pool 22 a
    simp [within] at w ⊢
    omega
  · let read : Quic.ExpandLabel.Reader := fun a => labels[a.toNat]!.toBitVec
    have eq : LiteralBytes (sample m) (reader m b) := by
      unfold LiteralBytes
      refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
      intro i hi
      unfold reader read
      rw [pos fit hi, pos (a:=0) (n:=22) (by decide) hi]
      simp
      omega
    exact eq
  · intro eq
    have head := congrArg List.head? eq
    change some (UInt8.ofBitVec (reader m b (Quic.HkdfExtract.atByte 0x10000 0))) =
      some (UInt8.ofBitVec (reader m (b+1) (Quic.HkdfExtract.atByte 0x10000 0))) at head
    have lt : (Quic.HkdfExtract.atByte 0x10000 0).toNat < (sample m).pool.toNat := by
      change 65536 < _
      omega
    simp only [reader,if_pos lt] at head
    have bad : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj head)
    bv_omega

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
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples m geo⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.DeriveKeys.Registered
