import Proofs.QuicStreamAdvanceX86Lift
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


theorem wrapperBound {i : Nat} (site : i ∈ x86Sites) : i < 202 := by
  have bound : ∀ j ∈ x86Sites, j < 202 := by decide +kernel
  exact bound _ site

theorem wrapperIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i : Nat} (site : i ∈ x86Sites) : (p.code os.profile).Contains (addr p.entry i) :=
  address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rw [code_size]; exact wrapperBound site)

theorem calleeIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i : Nat} (site : i ∈ Quic.HeapFree.X86_64.sites) : (p.callee os.profile).Contains (addr p.heapEntry i) :=
  address_inside p.heapEntry geo.heapCodeValid (by
    change i < (p.callee os.profile).size
    rw [callee_size]
    exact Quic.HeapFree.X86_64.site_bound site)

theorem apart {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i j : Nat} (hi : i ∈ x86Sites) (hj : j ∈ Quic.HeapFree.X86_64.sites) :
    addr p.entry i ≠ addr p.heapEntry j := by
  intro eq
  exact geo.codeApart _ (wrapperIn geo hi) (eq ▸ calleeIn geo hj)

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ x86Sites) (hj : j ∈ x86Sites)
    (eq : addr base i = addr base j) : i = j := by
  have small := wrapperBound hi
  have small' := wrapperBound hj
  have both := congrArg (· - base) eq
  simp only [addr,Quic.HeapFree.X86_64.addr,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem removeBound {i : Nat} (site : i ∈ Quic.RangesRemove.X86_64.offsets) : i < 73 :=
  (show ∀ j ∈ Quic.RangesRemove.X86_64.offsets, j < 73 by decide +kernel) _ site

theorem removeIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i : Nat} (site : i ∈ Quic.RangesRemove.X86_64.offsets) :
    (p.removal os.profile).Contains (addr (p.rangesPC os.profile) i) := by
  apply address_inside _ geo.removeValid
  change i < (p.removal os.profile).size
  rw [show (p.removal os.profile).size = 73 by cases os <;> rfl]
  exact removeBound site

theorem removeInj {base : Address} {i j : Nat} (hi : i ∈ Quic.RangesRemove.X86_64.offsets) (hj : j ∈ Quic.RangesRemove.X86_64.offsets)
    (eq : addr base i = addr base j) : i = j := by
  have small := removeBound hi
  have small' := removeBound hj
  have both := congrArg (· - base) eq
  simp only [addr,Quic.HeapFree.X86_64.addr,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem complete_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {s u t : Cpu} {xs ys} (x : FullSteps p.entry (p.rangesPC os.profile) p.heapEntry xs s u)
    (y : FullSteps p.entry (p.rangesPC os.profile) p.heapEntry ys s t) (hu : u.rip = p.ret) (ht : t.rip = p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ x86Sites) : p.ret ≠ addr p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.X86_64.sites) : p.ret ≠ addr p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  have removeRet {i} (site : i ∈ Quic.RangesRemove.X86_64.offsets) :
      p.ret ≠ addr (p.rangesPC os.profile) i := fun eq =>
    geo.removeReturn (eq ▸ removeIn geo site)
  have cross {i j} (hi : i ∈ x86Sites) (hj : j ∈ Quic.RangesRemove.X86_64.offsets) :
      addr p.entry i ≠ addr (p.rangesPC os.profile) j := fun eq =>
    geo.separateRemove (p.code os.profile) (by simp) _ (wrapperIn geo hi) (eq ▸ removeIn geo hj)
  have removeHeap {i j} (hi : i ∈ Quic.RangesRemove.X86_64.offsets) (hj : j ∈ Quic.HeapFree.X86_64.sites) :
      addr (p.rangesPC os.profile) i ≠ addr p.heapEntry j := fun eq =>
    geo.separateRemove (p.callee os.profile) (by simp) _ (calleeIn geo hj) (eq ▸ removeIn geo hi)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ _ => exact False.elim (wrap site (hu.symm.trans pc))
    | removal site pc _ _ _ => exact False.elim (removeRet site (hu.symm.trans pc))
    | callee site pc _ _ _ => exact False.elim (heap site (hu.symm.trans pc))
  | wrapper hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (wrap hi (ht.symm.trans pc))
    | callee hj pc' _ _ _ => exact False.elim (apart geo hi hj (pc.symm.trans pc'))
    | wrapper hj pc' _ other tail =>
      have same := wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | removal hj pc' _ _ _ => exact False.elim (cross hi hj (pc.symm.trans pc'))
  | removal hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (removeRet hi (ht.symm.trans pc))
    | callee hj pc' _ _ _ => exact False.elim (removeHeap hi hj (pc.symm.trans pc'))
    | removal hj pc' _ other tail =>
      have same := removeInj hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | wrapper hj pc' _ _ _ => exact False.elim (cross hj hi (pc'.symm.trans pc))
  | callee hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (heap hi (ht.symm.trans pc))
    | wrapper hj pc' _ _ _ => exact False.elim (apart geo hj hi (pc'.symm.trans pc))
    | callee hj pc' _ other tail =>
      have same := Quic.HeapFree.X86_64.site_injective hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | removal hj pc' _ _ _ => exact False.elim (removeHeap hj hi (pc'.symm.trans pc))

end Quic.StreamAdvance.X86_64
