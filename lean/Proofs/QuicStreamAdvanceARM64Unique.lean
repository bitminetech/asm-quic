import Proofs.QuicStreamAdvanceARM64Lift
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


theorem remove_site_injective {base : Address} {i j : Fin Quic.RangesRemove.ARM64.words.length}
    (eq : base + BitVec.ofNat 64 (4 * i.val) = base + BitVec.ofNat 64 (4 * j.val)) :
    i = j := by
  have a := congrArg (· - base) eq
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  have il : i.val < 21 := i.isLt
  have jl : j.val < 21 := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4 * j.val < 2^64 by omega)] at b
  exact Fin.ext (by omega)

theorem remove_step_det {base : Address} {s t u : State}
    (step : Step (Quic.RangesRemove.ARM64.program base) s t) (other : Step (Quic.RangesRemove.ARM64.program base) s u) : t = u := by
  have noExtern : (Quic.RangesRemove.ARM64.program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

theorem removeIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Fin Quic.RangesRemove.ARM64.words.length) :
    (p.removal os.profile).Contains (p.rangesPC os.profile + BitVec.ofNat 64 (4 * i.val)) := by
  apply address_inside _ geo.removeValid
  change 4 * i.val < (p.removal os.profile).size
  rw [show (p.removal os.profile).size = 84 by cases os <;> rfl]
  have small : i.val < 21 := i.isLt
  omega

theorem complete_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {s u t : State} {xs ys} (x : FullSteps p.entry (p.rangesPC os.profile) p.heapEntry xs s u)
    (y : FullSteps p.entry (p.rangesPC os.profile) p.heapEntry ys s t) (hu : u.pc = p.ret) (ht : t.pc = p.ret) :
    xs = ys ∧ u = t := by
  have wrap : ∀ i : Fin words.length, p.ret ≠ p.entry + BitVec.ofNat 64 (4 * i.val) := by
    intro i eq
    exact geo.returnSeparate _ (by simp) (eq ▸ wrapper_site_inside geo i)
  have heap : ∀ i : HFin, p.ret ≠ p.heapEntry + BitVec.ofNat 64 (4 * i.val) := by
    intro i eq
    exact geo.returnSeparate _ (by simp) (eq ▸ callee_site_inside geo i)
  have apart : ∀ i : Fin words.length, ∀ j : HFin,
      p.entry + BitVec.ofNat 64 (4 * i.val) ≠ p.heapEntry + BitVec.ofNat 64 (4 * j.val) := by
    intro i j eq
    exact geo.codeApart _ (wrapper_site_inside geo i) (eq ▸ callee_site_inside geo j)
  have removeRet : ∀ i : Fin Quic.RangesRemove.ARM64.words.length, p.ret ≠ p.rangesPC os.profile + BitVec.ofNat 64 (4 * i.val) :=
    fun i eq => geo.removeReturn (eq ▸ removeIn geo i)
  have cross : ∀ i : Fin words.length, ∀ j : Fin Quic.RangesRemove.ARM64.words.length,
      p.entry + BitVec.ofNat 64 (4 * i.val) ≠ p.rangesPC os.profile + BitVec.ofNat 64 (4 * j.val) :=
    fun i j eq => geo.separateRemove (p.code os.profile) (by simp) _ (wrapper_site_inside geo i) (eq ▸ removeIn geo j)
  have removeHeap : ∀ i : Fin Quic.RangesRemove.ARM64.words.length, ∀ j : HFin,
      p.rangesPC os.profile + BitVec.ofNat 64 (4 * i.val) ≠ p.heapEntry + BitVec.ofNat 64 (4 * j.val) :=
    fun i j eq => geo.separateRemove (p.callee os.profile) (by simp) _ (callee_site_inside geo j) (eq ▸ removeIn geo i)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl, rfl⟩
    | wrapper pc _ _ => exact False.elim (wrap _ (hu.symm.trans pc))
    | removal pc _ _ => exact False.elim (removeRet _ (hu.symm.trans pc))
    | callee pc _ _ => exact False.elim (heap _ (hu.symm.trans pc))
  | @wrapper s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (wrap _ (ht.symm.trans pc))
    | @wrapper _ w _ j ys pc' step' tail =>
      have same : i = j := wrapper_site_injective (pc.symm.trans pc')
      subst j
      have eq : v = w := wrapper_step_det step step'
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail hu ht
      exact ⟨rfl, rfl⟩
    | callee pc' _ _ => exact False.elim (apart _ _ (pc.symm.trans pc'))
    | removal pc' _ _ => exact False.elim (cross _ _ (pc.symm.trans pc'))
  | @removal s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (removeRet _ (ht.symm.trans pc))
    | @removal _ w _ j ys pc' step' tail =>
      have same : i = j := remove_site_injective (pc.symm.trans pc')
      subst j
      have eq : v = w := remove_step_det step step'
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail hu ht
      exact ⟨rfl, rfl⟩
    | callee pc' _ _ => exact False.elim (removeHeap _ _ (pc.symm.trans pc'))
    | wrapper pc' _ _ => exact False.elim (cross _ _ (pc'.symm.trans pc))
  | @callee s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (heap _ (ht.symm.trans pc))
    | wrapper pc' _ _ => exact False.elim (apart _ _ (pc'.symm.trans pc))
    | @callee _ w _ j ys pc' step' tail =>
      have same : i = j := Quic.HeapFree.ARM64.site_injective (pc.symm.trans pc')
      subst j
      have eq : v = w := Quic.HeapFree.ARM64.steps_det step step'
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail hu ht
      exact ⟨rfl, rfl⟩
    | removal pc' _ _ => exact False.elim (removeHeap _ _ (pc'.symm.trans pc))

end Quic.StreamAdvance.ARM64
