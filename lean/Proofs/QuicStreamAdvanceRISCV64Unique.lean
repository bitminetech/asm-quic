import Proofs.QuicStreamAdvanceRISCV64Lift
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {p : Buffers}

theorem wrapperBound {i : Nat} (site : i ∈ rvSites) : i < 174 := by
  have bound : ∀ j ∈ rvSites, j < 174 := by decide +kernel
  exact bound _ site

theorem wrapperIn (geo : Geometry .linuxRV p)
    {i : Nat} (site : i ∈ rvSites) : (p.code .linuxRV).Contains (address p.entry i) :=
  address_inside _ geo.codeValid (wrapperBound site)

theorem calleeIn (geo : Geometry .linuxRV p)
    {i : Nat} (site : i ∈ Quic.HeapFree.RISCV64.sites) :
    (p.callee .linuxRV).Contains (address p.heapEntry i) :=
  address_inside _ geo.heapCodeValid (by
    change i < 196
    have := Quic.HeapFree.RISCV64.site_bound site
    omega)

theorem apart {p : Buffers} (geo : Geometry .linuxRV p)
    {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ Quic.HeapFree.RISCV64.sites) :
    address p.entry i ≠ address p.heapEntry j := by
  intro eq
  exact geo.codeApart _ (wrapperIn geo hi) (eq ▸ calleeIn geo hj)

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (eq : address base i = address base j) : i = j := by
  have small := wrapperBound hi
  have small' := wrapperBound hj
  have both := congrArg (· - base) eq
  simp only [address,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem removeBound {i : Nat} (site : i ∈ Quic.RangesRemove.RISCV64.sites) : i < 68 :=
  (show ∀ j ∈ Quic.RangesRemove.RISCV64.sites, j < 68 by decide +kernel) _ site

theorem removeIn {p : Buffers} (geo : Geometry .linuxRV p)
    {i : Nat} (site : i ∈ Quic.RangesRemove.RISCV64.sites) :
    (p.removal .linuxRV).Contains (address (p.rangesPC .linuxRV) i) := by
  apply address_inside _ geo.removeValid
  exact removeBound site

theorem removeInj {base : Address} {i j : Nat} (hi : i ∈ Quic.RangesRemove.RISCV64.sites) (hj : j ∈ Quic.RangesRemove.RISCV64.sites)
    (eq : address base i = address base j) : i = j := by
  have small := removeBound hi
  have small' := removeBound hj
  have both := congrArg (· - base) eq
  simp only [address,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem complete_unique {p : Buffers} (geo : Geometry .linuxRV p)
    {s u t : RAMMachine} {xs ys} (x : FullSteps p.entry (p.rangesPC .linuxRV) p.heapEntry xs s u)
    (y : FullSteps p.entry (p.rangesPC .linuxRV) p.heapEntry ys s t) (hu : u.regs.get? .PC = some p.ret) (ht : t.regs.get? .PC = some p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ rvSites) : p.ret ≠ address p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.RISCV64.sites) : p.ret ≠ address p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  have removeRet {i} (site : i ∈ Quic.RangesRemove.RISCV64.sites) :
      p.ret ≠ address (p.rangesPC .linuxRV) i := fun eq =>
    geo.removeReturn (eq ▸ removeIn geo site)
  have cross {i j} (hi : i ∈ rvSites) (hj : j ∈ Quic.RangesRemove.RISCV64.sites) :
      address p.entry i ≠ address (p.rangesPC .linuxRV) j := fun eq =>
    geo.separateRemove (p.code .linuxRV) (by simp) _ (wrapperIn geo hi) (eq ▸ removeIn geo hj)
  have removeHeap {i j} (hi : i ∈ Quic.RangesRemove.RISCV64.sites) (hj : j ∈ Quic.HeapFree.RISCV64.sites) :
      address (p.rangesPC .linuxRV) i ≠ address p.heapEntry j := fun eq =>
    geo.separateRemove (p.callee .linuxRV) (by simp) _ (calleeIn geo hj) (eq ▸ removeIn geo hi)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ => exact False.elim (wrap site (Option.some.inj (hu.symm.trans pc)))
    | removal site pc _ _ => exact False.elim (removeRet site (Option.some.inj (hu.symm.trans pc)))
    | callee site pc _ _ => exact False.elim (heap site (Option.some.inj (hu.symm.trans pc)))
  | wrapper hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (wrap hi (Option.some.inj (ht.symm.trans pc)))
    | callee hj pc' _ _ => exact False.elim (apart geo hi hj (Option.some.inj (pc.symm.trans pc')))
    | wrapper hj pc' other tail =>
      have same := wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | removal hj pc' _ _ => exact False.elim (cross hi hj (Option.some.inj (pc.symm.trans pc')))
  | removal hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (removeRet hi (Option.some.inj (ht.symm.trans pc)))
    | callee hj pc' _ _ => exact False.elim (removeHeap hi hj (Option.some.inj (pc.symm.trans pc')))
    | removal hj pc' other tail =>
      have same := removeInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | wrapper hj pc' _ _ => exact False.elim (cross hj hi (Option.some.inj (pc'.symm.trans pc)))
  | callee hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (heap hi (Option.some.inj (ht.symm.trans pc)))
    | wrapper hj pc' _ _ => exact False.elim (apart geo hj hi (Option.some.inj (pc'.symm.trans pc)))
    | callee hj pc' other tail =>
      have same := Quic.HeapFree.RISCV64.site_injective hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | removal hj pc' _ _ => exact False.elim (removeHeap hj hi (Option.some.inj (pc'.symm.trans pc)))

end Quic.StreamAdvance.RISCV64
