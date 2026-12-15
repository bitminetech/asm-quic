import Proofs.QuicStreamAdvanceARM64Steps

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.StreamAdvance.Registered

abbrev HFin := Fin Quic.HeapFree.ARM64.words.length

theorem address_inside (base : Address) {off length : Nat}
    (valid : (Region.mk base length).Valid) (lt : off < length) :
    (Region.mk base length).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat + length ≤ 2^64 at valid
  have fit : off < 2^64 := by omega
  have addFit : base.toNat + (BitVec.ofNat 64 off).toNat < 2^64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    omega
  change base.toNat ≤ (base + BitVec.ofNat 64 off).toNat ∧
    (base + BitVec.ofNat 64 off).toNat < base.toNat + length
  rw [BitVec.toNat_add_of_lt addFit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega

theorem code_size (os : OS) (p : Buffers) : (p.code os.profile).size = 212 := by
  cases os <;> rfl

theorem callee_size (os : OS) (p : Buffers) : (p.callee os.profile).size = 240 := by
  cases os <;> rfl

theorem wrapper_site_inside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Fin words.length) :
    (p.code os.profile).Contains (p.entry + BitVec.ofNat 64 (4 * i.val)) := by
  apply address_inside p.entry geo.codeValid
  change 4 * i.val < (p.code os.profile).size
  rw [code_size]
  have hi : i.val < 53 := i.isLt
  omega

theorem callee_site_inside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : HFin) :
    (p.callee os.profile).Contains (p.heapEntry + BitVec.ofNat 64 (4 * i.val)) := by
  apply address_inside p.heapEntry geo.heapCodeValid
  change 4 * i.val < (p.callee os.profile).size
  rw [callee_size]
  have hi : i.val < 60 := i.isLt
  omega

theorem wrapper_site_injective {base : Address} {i j : Fin words.length}
    (eq : base + BitVec.ofNat 64 (4 * i.val) = base + BitVec.ofNat 64 (4 * j.val)) :
    i = j := by
  have a := congrArg (· - base) eq
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  have il : i.val < 53 := i.isLt
  have jl : j.val < 53 := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4 * j.val < 2^64 by omega)] at b
  exact Fin.ext (by omega)

theorem wrapper_step_det {base : Address} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

theorem first_return_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {s u t : State} {xs ys} (x : Steps p.entry p.heapEntry xs s u)
    (y : Steps p.entry p.heapEntry ys s t) (hu : u.pc = p.ret) (ht : t.pc = p.ret) :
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
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl, rfl⟩
    | wrapper pc _ _ => exact False.elim (wrap _ (hu.symm.trans pc))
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

end Quic.StreamAdvance.ARM64
