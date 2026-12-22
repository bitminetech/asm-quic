import Proofs.QuicInstallKeysMemory
import Expected.QuicInstallKeysRegistered
import Proofs.QuicPut24Contract

namespace Quic.InstallKeys.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

open Quic.ExpandLabel (Span collect_size)

open Quic.DeriveKeys (pos)
set_option maxHeartbeats 1200000

theorem samples (m : Model) (geo : PlacementOK m) : Samples m := by
  intro k r b
  let pool := (child m.profile).literals
  have far : 0x20000 + m.depth ≤ pool.toNat := geo.1
  have fit : pool.toNat + 22 ≤ 2^64 := geo.2.1
  have small (a : Addr) (k : Nat) (h : a.toNat + k ≤ 0x20000) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro p w g
    unfold within at w g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have range : 65880 ≤ (record (sample m k)).toNat ∧
      (record (sample m k)).toNat + 496 ≤ 69632 := by
    have eq := address (sample m k) (by cases k <;> simp only [sample] <;> decide +kernel)
    rw [eq]
    cases k <;> simp only [sample] <;> decide +kernel
  have control : role (sample m k) (reader m r b) = (if r then 1 else 0) := by
    refine Eq.trans (wordSame (m:=roleByte r) (a:=0x10010) ?_) ?_
    · intro i hi
      have loc := pos (a:=0x10010) (n:=8) (by decide) hi
      change _ = 65552 + i at loc
      unfold reader
      rw [if_pos (by change _ < pool.toNat;omega),if_pos (by omega)]
    · cases r <;> decide +kernel
  have validRole : role (sample m k) (reader m r b) = 0 ∨ role (sample m k) (reader m r b) = 1 := by
    rw [control];cases r <;> simp
  refine ⟨⟨?_,small 0x10010 8 (by decide),small _ 496 (by omega),small 0x11000 32 (by decide),
    small 0x11100 32 (by decide),⟨fit,?_⟩,?_⟩,?_,?_,control,valid _ _ validRole,(extent _).1,?_⟩
  · cases k <;> simp only [sample] <;> decide +kernel
  · intro a w g
    change within pool 22 a at w
    unfold within at w g
    change _ ∧ a.toNat < 131072 + m.depth at g
    omega
  · intro a w
    have loc : (output (sample m k)).toNat = (record (sample m k)).toNat + 272 :=
      pos (n:=496) (by omega) (by decide)
    change ¬within 0x11000 32 a ∧ ¬within 0x11100 32 a ∧ ¬within pool 22 a ∧ ¬within 0x10010 8 a
    unfold writable within at w
    simp [within]
    omega
  · let read : Quic.ExpandLabel.Reader := fun a => Quic.DeriveKeys.labels[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) pool 22 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
    intro i hi
    unfold reader read
    rw [pos fit hi, pos (a:=0) (n:=22) (by decide) hi]
    simp [pool];omega
  · change space (sample m k) = k
    cases k <;> rfl
  · intro eq
    have head := congrArg List.head? eq
    change some (UInt8.ofBitVec (reader m r b 0x11000)) =
      some (UInt8.ofBitVec (reader m r (b+1) 0x11000)) at head
    have lt : (0x11000 : Addr).toNat < (child m.profile).literals.toNat := by
      change 69632 < pool.toNat
      omega
    simp only [reader,if_pos lt,if_neg (by decide : ¬(0x11000 : Addr).toNat < 65560)] at head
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

end Quic.InstallKeys.Registered
