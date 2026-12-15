import Expected.QuicStreamResetLocalX86Complete
import Proofs.QuicStreamResetLocalX86Input
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


theorem localBound {i : Nat} (h : i ∈ x86Sites) : i < 69 :=
  (show ∀ x ∈ x86Sites, x < 69 by decide +kernel) i h

theorem localIn (geo : Geometry os.profile p) {i : Nat} (site : i ∈ x86Sites) :
    (p.code os.profile).Contains (addr p.entry i) := by
  apply within geo.codeValid
  rw [code_size]
  exact localBound site

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ x86Sites) (hj : j ∈ x86Sites)
    (eq : addr base i = addr base j) : i = j := by
  have small := localBound hi
  have small' := localBound hj
  have both := congrArg (· - base) eq
  simp only [addr,Quic.HeapFree.X86_64.addr,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

private theorem transferHit {r : Region} {v w : Address} (eq : v = w)
    (hit : r.Contains w) : r.Contains v := eq.symm ▸ hit

theorem complete_unique (geo : Geometry os.profile p) {s u t : Cpu} {xs ys}
    (x : FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry xs s u)
    (y : FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry ys s t)
    (hu : u.rip = p.ret)
    (ht : t.rip = p.ret) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper hi pc _ _ _ => exact False.elim (geo.ret (p.code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (localIn geo hi)))
    | drop hi pc _ _ _ => exact False.elim (geo.ret ((p.drop os.profile).code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDrop.X86_64.wrapperIn geo.child hi)))
    | receiver hi pc _ _ _ => exact False.elim (geo.ret ((p.receiver os.profile).code os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDropRx.X86_64.wrapperIn geo.room.child hi)))
    | callee hi pc _ _ _ => exact False.elim (geo.ret ((p.drop os.profile).callee os.profile) (by simp [images]) (transferHit (hu.symm.trans pc) (StreamDrop.X86_64.calleeIn geo.child hi)))
  | wrapper hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret (p.code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (localIn geo hi)))
    | wrapper hj pc' _ other tail =>
      have same := wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have equal := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | drop hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).code os.profile) (by simp [images]) _
        (localIn geo hi) (transferHit (pc.symm.trans pc') (StreamDrop.X86_64.wrapperIn geo.child hj)))
    | receiver hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.receiver os.profile).code os.profile) (by simp [images]) _
        (localIn geo hi) (transferHit (pc.symm.trans pc') (StreamDropRx.X86_64.wrapperIn geo.room.child hj)))
    | callee hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).callee os.profile) (by simp [images]) _
        (localIn geo hi) (transferHit (pc.symm.trans pc') (StreamDrop.X86_64.calleeIn geo.child hj)))
  | drop hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop os.profile).code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDrop.X86_64.wrapperIn geo.child hi)))
    | wrapper hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).code os.profile) (by simp [images]) _
        (localIn geo hj) (transferHit (pc'.symm.trans pc) (StreamDrop.X86_64.wrapperIn geo.child hi)))
    | drop hj pc' _ other tail =>
      have same := StreamDrop.X86_64.wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have equal := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | receiver hj pc' _ _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.X86_64.wrapperIn geo.child hi) (transferHit (pc.symm.trans pc') (StreamDropRx.X86_64.wrapperIn geo.room.child hj)))
    | callee hj pc' _ _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.X86_64.wrapperIn geo.child hi) (transferHit (pc.symm.trans pc') (StreamDrop.X86_64.calleeIn geo.child hj)))
  | receiver hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.receiver os.profile).code os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDropRx.X86_64.wrapperIn geo.room.child hi)))
    | wrapper hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.receiver os.profile).code os.profile) (by simp [images]) _
        (localIn geo hj) (transferHit (pc'.symm.trans pc) (StreamDropRx.X86_64.wrapperIn geo.room.child hi)))
    | drop hj pc' _ _ _ =>
      exact False.elim (geo.room.separate _
        (StreamDrop.X86_64.wrapperIn geo.child hj) (transferHit (pc'.symm.trans pc) (StreamDropRx.X86_64.wrapperIn geo.room.child hi)))
    | receiver hj pc' _ other tail =>
      have same := StreamDropRx.X86_64.wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have equal := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
    | callee hj pc' _ _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.X86_64.wrapperIn geo.room.child hi) (transferHit (pc.symm.trans pc') (StreamDrop.X86_64.calleeIn geo.child hj)))
  | callee hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (geo.ret ((p.drop os.profile).callee os.profile) (by simp [images]) (transferHit (ht.symm.trans pc) (StreamDrop.X86_64.calleeIn geo.child hi)))
    | wrapper hj pc' _ _ _ =>
      exact False.elim (geo.outerCode ((p.drop os.profile).callee os.profile) (by simp [images]) _
        (localIn geo hj) (transferHit (pc'.symm.trans pc) (StreamDrop.X86_64.calleeIn geo.child hi)))
    | drop hj pc' _ _ _ =>
      exact False.elim (geo.child.codeApart _
        (StreamDrop.X86_64.wrapperIn geo.child hj) (transferHit (pc'.symm.trans pc) (StreamDrop.X86_64.calleeIn geo.child hi)))
    | receiver hj pc' _ _ _ =>
      exact False.elim (geo.room.child.codeApart _
        (StreamDropRx.X86_64.wrapperIn geo.room.child hj) (transferHit (pc'.symm.trans pc) (StreamDrop.X86_64.calleeIn geo.child hi)))
    | callee hj pc' _ other tail =>
      have same := Quic.HeapFree.X86_64.site_injective hi hj (pc.symm.trans pc')
      subst_vars
      have equal := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩

theorem outerPath {a b c d : Address} {s u t : Cpu} {xs ys}
    (x : Steps a xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc live fetch _ ih => exact .wrapper site pc live fetch (ih y)

theorem innerPath {a b c d : Address} {s u t : Cpu} {xs ys}
    (x : StreamDrop.X86_64.FullSteps b c d xs s u) (y : FullSteps a b c d ys u t) :
    FullSteps a b c d (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc live fetch _ ih => exact .drop site pc live fetch (ih y)
  | receiver site pc live fetch _ ih => exact .receiver site pc live fetch (ih y)
  | callee site pc live fetch _ ih => exact .callee site pc live fetch (ih y)

end Quic.StreamResetLocal.X86_64
