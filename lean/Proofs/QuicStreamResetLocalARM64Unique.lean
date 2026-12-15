import Expected.QuicStreamResetLocalARM64Complete
import Proofs.QuicStreamResetLocalARM64Input
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}


theorem wrapper_site_injective {base : Address} {i j : Fin words.length}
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

theorem wrapper_step_det {base : Address} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

theorem localIn (geo : Geometry os.profile p) (i : Fin words.length) :
    (p.code os.profile).Contains (p.entry + BitVec.ofNat 64 (4 * i.val)) := by
  apply within geo.codeValid
  rw [code_size]
  have h : i.val < 21 := i.isLt
  omega

private theorem transferHit {r : Region} {v w : Address} (eq : v = w)
    (hit : r.Contains w) : r.Contains v := eq.symm ▸ hit

theorem complete_unique (geo : Geometry os.profile p) {s u t : State} {xs ys}
    (x : FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry xs s u)
    (y : FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry ys s t)
    (hu : u.pc = p.ret)
    (ht : t.pc = p.ret) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | @wrapper _ _ _ i _ pc _ _ => exact False.elim (geo.ret (p.code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (localIn geo i)))
    | @drop _ _ _ i _ pc _ _ => exact False.elim (geo.ret ((p.drop os.profile).code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDrop.ARM64.wrapper_site_inside geo.child i)))
    | @receiver _ _ _ i _ pc _ _ => exact False.elim (geo.ret ((p.receiver os.profile).code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDropRx.ARM64.wrapper_site_inside geo.room.child i)))
    | @callee _ _ _ i _ pc _ _ => exact False.elim (geo.ret ((p.drop os.profile).callee os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDrop.ARM64.callee_site_inside geo.child i)))
  | @wrapper s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (geo.ret (p.code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (localIn geo i)))
    | @wrapper _ w _ j ys pc' step' tail =>
      have same : i = j := wrapper_site_injective (pc.symm.trans pc')
      subst j
      have equal : v = w := wrapper_step_det step step'
      subst w
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | @drop _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).code os.profile) (by simp [images]) _
        (localIn geo i) (transferHit (pc.symm.trans pc') (StreamDrop.ARM64.wrapper_site_inside geo.child j)))
    | @receiver _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.receiver os.profile).code os.profile) (by simp [images]) _
        (localIn geo i) (transferHit (pc.symm.trans pc') (StreamDropRx.ARM64.wrapper_site_inside geo.room.child j)))
    | @callee _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).callee os.profile) (by simp [images]) _
        (localIn geo i) (transferHit (pc.symm.trans pc') (StreamDrop.ARM64.callee_site_inside geo.child j)))
  | @drop s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop os.profile).code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDrop.ARM64.wrapper_site_inside geo.child i)))
    | @wrapper _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).code os.profile) (by simp [images]) _
        (localIn geo j) (transferHit (pc'.symm.trans pc) (StreamDrop.ARM64.wrapper_site_inside geo.child i)))
    | @drop _ w _ j ys pc' step' tail =>
      have same : i = j := StreamDrop.ARM64.wrapper_site_injective (pc.symm.trans pc')
      subst j
      have equal : v = w := StreamDrop.ARM64.wrapper_step_det step step'
      subst w
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | @receiver _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.ARM64.wrapper_site_inside geo.child i) (transferHit (pc.symm.trans pc') (StreamDropRx.ARM64.wrapper_site_inside geo.room.child j)))
    | @callee _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.ARM64.wrapper_site_inside geo.child i) (transferHit (pc.symm.trans pc') (StreamDrop.ARM64.callee_site_inside geo.child j)))
  | @receiver s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.receiver os.profile).code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDropRx.ARM64.wrapper_site_inside geo.room.child i)))
    | @wrapper _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.receiver os.profile).code os.profile) (by simp [images]) _
        (localIn geo j) (transferHit (pc'.symm.trans pc) (StreamDropRx.ARM64.wrapper_site_inside geo.room.child i)))
    | @drop _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.ARM64.wrapper_site_inside geo.child j) (transferHit (pc'.symm.trans pc) (StreamDropRx.ARM64.wrapper_site_inside geo.room.child i)))
    | @receiver _ w _ j ys pc' step' tail =>
      have same : i = j := StreamDropRx.ARM64.wrapper_site_injective (pc.symm.trans pc')
      subst j
      have equal : v = w := StreamDropRx.ARM64.wrapper_step_det step step'
      subst w
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | @callee _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.ARM64.wrapper_site_inside geo.room.child i) (transferHit (pc.symm.trans pc') (StreamDrop.ARM64.callee_site_inside geo.child j)))
  | @callee s v u i xs pc step rest ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop os.profile).callee os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDrop.ARM64.callee_site_inside geo.child i)))
    | @wrapper _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).callee os.profile) (by simp [images]) _
        (localIn geo j) (transferHit (pc'.symm.trans pc) (StreamDrop.ARM64.callee_site_inside geo.child i)))
    | @drop _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.ARM64.wrapper_site_inside geo.child j) (transferHit (pc'.symm.trans pc) (StreamDrop.ARM64.callee_site_inside geo.child i)))
    | @receiver _ _ _ j _ pc' _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.ARM64.wrapper_site_inside geo.room.child j) (transferHit (pc'.symm.trans pc) (StreamDrop.ARM64.callee_site_inside geo.child i)))
    | @callee _ w _ j ys pc' step' tail =>
      have same : i = j := Quic.HeapFree.ARM64.site_injective (pc.symm.trans pc')
      subst j
      have equal : v = w := Quic.HeapFree.ARM64.steps_det step step'
      subst w
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩

theorem outerPath {a b c d : Address} {s u t : State} {xs ys}
    (x : Steps a xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper pc step _ ih => exact .wrapper pc step (ih y)

theorem innerPath {a b c d : Address} {s u t : State} {xs ys}
    (x : StreamDrop.ARM64.FullSteps b c d xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper pc step _ ih => exact .drop pc step (ih y)
  | receiver pc step _ ih => exact .receiver pc step (ih y)
  | callee pc step _ ih => exact .callee pc step (ih y)

end Quic.StreamResetLocal.ARM64
