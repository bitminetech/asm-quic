import Proofs.QuicStreamDropARM64Restore
import Expected.QuicStreamDropARM64Path

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem complete_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (room : Room os.profile p)
    {s u t : State} {xs ys} (x : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry xs s u)
    (y : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys s t) (hu : u.pc = p.ret) (ht : t.pc = p.ret) :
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
  let q := receiveBuffers os.profile p
  have rxRet : ∀ i : Fin StreamDropRx.ARM64.words.length, p.ret ≠ q.entry + BitVec.ofNat 64 (4 * i.val) :=
    fun i eq => room.returnCode (eq ▸ StreamDropRx.ARM64.wrapper_site_inside room.child i)
  have cross : ∀ i : Fin words.length, ∀ j : Fin StreamDropRx.ARM64.words.length,
      p.entry + BitVec.ofNat 64 (4 * i.val) ≠ q.entry + BitVec.ofNat 64 (4 * j.val) :=
    fun i j eq => room.separate _ (wrapper_site_inside geo i) (eq ▸ StreamDropRx.ARM64.wrapper_site_inside room.child j)
  have rxHeap : ∀ i : Fin StreamDropRx.ARM64.words.length, ∀ j : HFin,
      q.entry + BitVec.ofNat 64 (4 * i.val) ≠ p.heapEntry + BitVec.ofNat 64 (4 * j.val) :=
    fun i j eq => room.child.codeApart _ (StreamDropRx.ARM64.wrapper_site_inside room.child i)
      (eq ▸ StreamDropRx.ARM64.callee_site_inside room.child j)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl, rfl⟩
    | wrapper pc _ _ => exact False.elim (wrap _ (hu.symm.trans pc))
    | receiver pc _ _ => exact False.elim (rxRet _ (hu.symm.trans pc))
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
    | receiver pc' _ _ => exact False.elim (cross _ _ (pc.symm.trans pc'))
  | @receiver s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (rxRet _ (ht.symm.trans pc))
    | @receiver _ w _ j ys pc' step' tail =>
      have same : i = j := StreamDropRx.ARM64.wrapper_site_injective (pc.symm.trans pc')
      subst j
      have eq : v = w := StreamDropRx.ARM64.wrapper_step_det step step'
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail hu ht
      exact ⟨rfl, rfl⟩
    | callee pc' _ _ => exact False.elim (rxHeap _ _ (pc.symm.trans pc'))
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
    | receiver pc' _ _ => exact False.elim (rxHeap _ _ (pc'.symm.trans pc))

theorem outerPath {p : Buffers} {s u t : State} {xs ys}
    (prefixRun : Steps p.entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper pc step _ ih => exact .wrapper pc step (ih tail)
  | callee pc step _ ih => exact .callee pc step (ih tail)

theorem innerPath {p : Buffers} {s u t : State} {xs ys}
    (prefixRun : StreamDropRx.ARM64.Steps (receiveBuffers os.profile p).entry p.heapEntry xs s u)
    (tail : FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry ys u t) :
    FullSteps p.entry (receiveBuffers os.profile p).entry p.heapEntry (xs ++ ys) s t := by
  induction prefixRun with
  | stop => exact tail
  | wrapper pc step _ ih => exact .receiver pc step (ih tail)
  | callee pc step _ ih => exact .callee pc step (ih tail)

end Quic.StreamDrop.ARM64
