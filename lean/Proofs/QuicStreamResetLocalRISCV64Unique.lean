import Expected.QuicStreamResetLocalRISCV64Complete
import Proofs.QuicStreamResetLocalRISCV64Input
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


theorem localBound {i : Nat} (h : i ∈ rvSites) : i < 72 :=
  (show ∀ x ∈ rvSites, x < 72 by decide +kernel) i h

theorem localIn (geo : Geometry .linuxRV p) {i : Nat} (site : i ∈ rvSites) :
    (p.code .linuxRV).Contains (address p.entry i) := by
  apply within geo.codeValid
  exact localBound site

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (eq : address base i = address base j) : i = j := by
  have small := localBound hi
  have small' := localBound hj
  have both := congrArg (· - base) eq
  simp only [address,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

private theorem transferHit {r : Region} {v w : Address} (eq : v = w)
    (hit : r.Contains w) : r.Contains v := eq.symm ▸ hit

theorem complete_unique (geo : Geometry .linuxRV p) {s u t : RAMMachine} {xs ys}
    (x : FullSteps p.entry p.dropEntry (p.receiver .linuxRV).entry p.heapEntry xs s u)
    (y : FullSteps p.entry p.dropEntry (p.receiver .linuxRV).entry p.heapEntry ys s t)
    (hu : u.regs.get? .PC = some p.ret)
    (ht : t.regs.get? .PC = some p.ret) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper hi pc _ _ => exact False.elim (geo.ret (p.code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (hu.symm.trans pc)) (localIn geo hi)))
    | drop hi pc _ _ => exact False.elim (geo.ret ((p.drop .linuxRV).code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (hu.symm.trans pc)) (StreamDrop.RISCV64.wrapperIn geo.child hi)))
    | receiver hi pc _ _ => exact False.elim (geo.ret ((p.receiver .linuxRV).code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (hu.symm.trans pc)) (StreamDropRx.RISCV64.wrapperIn geo.room.child hi)))
    | callee hi pc _ _ => exact False.elim (geo.ret ((p.drop .linuxRV).callee .linuxRV) (by simp [images]) (transferHit (Option.some.inj (hu.symm.trans pc)) (StreamDrop.RISCV64.calleeIn geo.child hi)))
  | wrapper hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret (p.code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (ht.symm.trans pc)) (localIn geo hi)))
    | wrapper hj pc' other tail =>
      have same := wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have equal := loaded.symm.trans other
      cases equal
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | drop hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop .linuxRV).code .linuxRV) (by simp [images]) _
        (localIn geo hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDrop.RISCV64.wrapperIn geo.child hj)))
    | receiver hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.receiver .linuxRV).code .linuxRV) (by simp [images]) _
        (localIn geo hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDropRx.RISCV64.wrapperIn geo.room.child hj)))
    | callee hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop .linuxRV).callee .linuxRV) (by simp [images]) _
        (localIn geo hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDrop.RISCV64.calleeIn geo.child hj)))
  | drop hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop .linuxRV).code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (ht.symm.trans pc)) (StreamDrop.RISCV64.wrapperIn geo.child hi)))
    | wrapper hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop .linuxRV).code .linuxRV) (by simp [images]) _
        (localIn geo hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDrop.RISCV64.wrapperIn geo.child hi)))
    | drop hj pc' other tail =>
      have same := StreamDrop.RISCV64.wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have equal := loaded.symm.trans other
      cases equal
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | receiver hj pc' _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.RISCV64.wrapperIn geo.child hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDropRx.RISCV64.wrapperIn geo.room.child hj)))
    | callee hj pc' _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.RISCV64.wrapperIn geo.child hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDrop.RISCV64.calleeIn geo.child hj)))
  | receiver hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.receiver .linuxRV).code .linuxRV) (by simp [images]) (transferHit (Option.some.inj (ht.symm.trans pc)) (StreamDropRx.RISCV64.wrapperIn geo.room.child hi)))
    | wrapper hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.receiver .linuxRV).code .linuxRV) (by simp [images]) _
        (localIn geo hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDropRx.RISCV64.wrapperIn geo.room.child hi)))
    | drop hj pc' _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.RISCV64.wrapperIn geo.child hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDropRx.RISCV64.wrapperIn geo.room.child hi)))
    | receiver hj pc' other tail =>
      have same := StreamDropRx.RISCV64.wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have equal := loaded.symm.trans other
      cases equal
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | callee hj pc' _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.RISCV64.wrapperIn geo.room.child hi) (transferHit (Option.some.inj (pc.symm.trans pc')) (StreamDrop.RISCV64.calleeIn geo.child hj)))
  | callee hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop .linuxRV).callee .linuxRV) (by simp [images]) (transferHit (Option.some.inj (ht.symm.trans pc)) (StreamDrop.RISCV64.calleeIn geo.child hi)))
    | wrapper hj pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop .linuxRV).callee .linuxRV) (by simp [images]) _
        (localIn geo hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDrop.RISCV64.calleeIn geo.child hi)))
    | drop hj pc' _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.RISCV64.wrapperIn geo.child hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDrop.RISCV64.calleeIn geo.child hi)))
    | receiver hj pc' _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.RISCV64.wrapperIn geo.room.child hj) (transferHit (Option.some.inj (pc'.symm.trans pc)) (StreamDrop.RISCV64.calleeIn geo.child hi)))
    | callee hj pc' other tail =>
      have same := Quic.HeapFree.RISCV64.site_injective hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have equal := loaded.symm.trans other
      cases equal
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩

theorem outerPath {a b c d : Address} {s u t : RAMMachine} {xs ys}
    (x : Steps a xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc ran _ ih => exact .wrapper site pc ran (ih y)

theorem innerPath {a b c d : Address} {s u t : RAMMachine} {xs ys}
    (x : StreamDrop.RISCV64.FullSteps b c d xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc ran _ ih => exact .drop site pc ran (ih y)
  | receiver site pc ran _ ih => exact .receiver site pc ran (ih y)
  | callee site pc ran _ ih => exact .callee site pc ran (ih y)

end Quic.StreamResetLocal.RISCV64
