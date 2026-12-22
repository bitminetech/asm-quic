import Proofs.QuicKeyUpdateRegistered
import Proofs.QuicMaybeKeyUpdateReference
import Expected.QuicMaybeKeyUpdateRegistered
import Proofs.QuicPut24Contract

namespace Quic.MaybeKeyUpdate.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem isSome_eq (g : Gate) (c : Clock) (x : Quic.KeyUpdate.Input) :
    (reference g c x).isSome = decide (due g) := by
  unfold reference
  split <;> simp_all

theorem samples (m : Model) (geo : PlacementOK m) : Samples m := by
  refine ⟨Quic.KeyUpdate.Registered.samples _ geo.1,?_,?_⟩
  · refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩,?_,by decide,by decide⟩
    all_goals intro a h k; simp [within] at h k; omega
  · intro active
    let p := Quic.KeyUpdate.Registered.sample m.rotation
    have yes (b : BitVec 8) (v : Bool) (hb : b = 0 ∨ b = 1) :
        Quic.KeyUpdate.Valid (Quic.KeyUpdate.input p (fixture v b)) := by
      apply Quic.KeyUpdate.valid <;> left
      · change Quic.CrxTouches.Registered.read64 (fixture v b) 0x10010 = 0
        rcases hb with rfl|rfl <;> cases v <;> decide +kernel
      · change Quic.CrxTouches.Registered.read64 (fixture v b) 0x107c8 = 0
        rcases hb with rfl|rfl <;> cases v <;> decide +kernel
    have distinct : (Quic.KeyUpdate.input p (fixture active 0)).client ≠
        (Quic.KeyUpdate.input p (fixture active 1)).client := by
      intro h
      have head := congrArg List.head? h
      cases active <;> change (some (0 : UInt8)) = some 1 at head <;> contradiction
    dsimp only
    refine ⟨?_,?_,yes _ _ (.inl rfl),yes _ _ (.inr rfl),distinct,?_,?_⟩
    · change gate 0x10000 0x11000 _ = gate 0x10000 0x11000 _
      unfold gate
      rw [Gate.mk.injEq]
      cases active <;> decide +kernel
    · change clock 0x10000 0x11000 _ = clock 0x10000 0x11000 _
      unfold clock
      rw [Clock.mk.injEq]
      cases active <;> decide +kernel
    all_goals
      have test : (decide (due (gate 0x10000 0x11000 (fixture active 0)))) = active := by
        cases active <;> decide +kernel
      exact (isSome_eq _ _ _).trans test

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

end Quic.MaybeKeyUpdate.Registered
