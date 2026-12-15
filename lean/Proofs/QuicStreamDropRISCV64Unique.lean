import Proofs.QuicStreamDropRISCV64Restore
import Expected.QuicStreamDropRISCV64Path

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem complete_unique {p : Buffers} (geo : Geometry .linuxRV p)
    (room : Room .linuxRV p)
    {s u t : RAMMachine} {xs ys} (x : FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry xs s u)
    (y : FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry ys s t) (hu : u.regs.get? .PC = some p.ret) (ht : t.regs.get? .PC = some p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ rvSites) : p.ret ≠ address p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.RISCV64.sites) : p.ret ≠ address p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  let q := receiveBuffers .linuxRV p
  have rxRet {i} (site : i ∈ StreamDropRx.Registered.rvSites) :
      p.ret ≠ address q.entry i := fun eq =>
    room.returnCode (eq ▸ StreamDropRx.RISCV64.wrapperIn room.child site)
  have cross {i j} (hi : i ∈ rvSites) (hj : j ∈ StreamDropRx.Registered.rvSites) :
      address p.entry i ≠ address q.entry j := fun eq =>
    room.separate _ (wrapperIn geo hi) (eq ▸ StreamDropRx.RISCV64.wrapperIn room.child hj)
  have rxHeap := @StreamDropRx.RISCV64.apart q room.child
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ => exact False.elim (wrap site (Option.some.inj (hu.symm.trans pc)))
    | receiver site pc _ _ => exact False.elim (rxRet site (Option.some.inj (hu.symm.trans pc)))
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
    | receiver hj pc' _ _ => exact False.elim (cross hi hj (Option.some.inj (pc.symm.trans pc')))
  | receiver hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (rxRet hi (Option.some.inj (ht.symm.trans pc)))
    | callee hj pc' _ _ => exact False.elim (rxHeap hi hj (Option.some.inj (pc.symm.trans pc')))
    | receiver hj pc' other tail =>
      have same := StreamDropRx.RISCV64.wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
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
    | receiver hj pc' _ _ => exact False.elim (rxHeap hj hi (Option.some.inj (pc'.symm.trans pc)))

theorem outerPath {p : Buffers} {s u t : RAMMachine} {xs ys}
    (prefixRun : Steps p.entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper site pc executed _ ih => exact .wrapper site pc executed (ih tail)
  | callee site pc executed _ ih => exact .callee site pc executed (ih tail)

theorem innerPath {p : Buffers} {s u t : RAMMachine} {xs ys}
    (prefixRun : StreamDropRx.RISCV64.Steps (receiveBuffers .linuxRV p).entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers .linuxRV p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper site pc executed _ ih => exact .receiver site pc executed (ih tail)
  | callee site pc executed _ ih => exact .callee site pc executed (ih tail)

end Quic.StreamDrop.RISCV64
