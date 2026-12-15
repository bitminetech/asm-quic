import Proofs.QuicStreamDropX86Restore
import Expected.QuicStreamDropX86Path

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem complete_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (room : Room os.profile p)
    {s u t : Cpu} {xs ys} (x : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry xs s u)
    (y : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys s t) (hu : u.rip = p.ret) (ht : t.rip = p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ x86Sites) : p.ret ≠ addr p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.X86_64.sites) : p.ret ≠ addr p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  let q := receiveBuffers os.profile p
  have rxRet {i} (site : i ∈ StreamDropRx.Registered.x86Sites) :
      p.ret ≠ addr q.entry i := fun eq =>
    room.returnCode (eq ▸ StreamDropRx.X86_64.wrapperIn room.child site)
  have cross {i j} (hi : i ∈ x86Sites) (hj : j ∈ StreamDropRx.Registered.x86Sites) :
      addr p.entry i ≠ addr q.entry j := fun eq =>
    room.separate _ (wrapperIn geo hi) (eq ▸ StreamDropRx.X86_64.wrapperIn room.child hj)
  have rxHeap := @StreamDropRx.X86_64.apart os q room.child
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ _ => exact False.elim (wrap site (hu.symm.trans pc))
    | receiver site pc _ _ _ => exact False.elim (rxRet site (hu.symm.trans pc))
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
    | receiver hj pc' _ _ _ => exact False.elim (cross hi hj (pc.symm.trans pc'))
  | receiver hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (rxRet hi (ht.symm.trans pc))
    | callee hj pc' _ _ _ => exact False.elim (rxHeap hi hj (pc.symm.trans pc'))
    | receiver hj pc' _ other tail =>
      have same := StreamDropRx.X86_64.wrapperInj hi hj (pc.symm.trans pc')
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
    | receiver hj pc' _ _ _ => exact False.elim (rxHeap hj hi (pc'.symm.trans pc))

theorem outerPath {p : Buffers} {s u t : Cpu} {xs ys}
    (prefixRun : Steps p.entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper site pc live loaded _ ih => exact .wrapper site pc live loaded (ih tail)
  | callee site pc live loaded _ ih => exact .callee site pc live loaded (ih tail)

theorem innerPath {p : Buffers} {s u t : Cpu} {xs ys}
    (prefixRun : StreamDropRx.X86_64.Steps (receiveBuffers os.profile p).entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper site pc live loaded _ ih => exact .receiver site pc live loaded (ih tail)
  | callee site pc live loaded _ ih => exact .callee site pc live loaded (ih tail)

end Quic.StreamDrop.X86_64
