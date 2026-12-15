import Proofs.QuicHeapAllocRegion
import Expected.QuicStreamResetLocalContract
import Proofs.QuicStreamResetLocalBridge
import Proofs.QuicStreamDropLink

namespace Quic.StreamResetLocal.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.Put24.Contract (Load Profile)

variable {profile : Profile} {p : Buffers} {m : Bytes}

theorem Input.queues (a : Input m p) : Queues a.heap (streamOf m p) a.tx a.rx :=
  ⟨a.slot,a.send,a.pending⟩

theorem Input.fits (a : Input m p) : streamOf m p + 352 ≤ p.extent :=
  Nat.le_trans a.slot.beforeHeap (Nat.le_trans (Nat.le_add_right _ _) a.heap.containsHeap.2)

theorem Input.flagsFit (a : Input m p) : StreamDrop.flagsField (streamOf m p) + 8 ≤ p.extent := by
  have := a.fits
  unfold StreamDrop.flagsField
  omega

theorem Input.codeFit (a : Input m p) : codeField (streamOf m p) + 8 ≤ p.extent := by
  have := a.fits
  unfold codeField
  omega

theorem Geometry.stateValid (g : Geometry profile p) : p.stateRegion.Valid := g.child.stateValid
theorem Geometry.offsetValid (g : Geometry profile p) : p.offsetRegion.Valid := g.child.offsetValid
theorem Geometry.aligned (g : Geometry profile p) :
    p.state.toNat % 8 = 0 ∧ p.offset.toNat % 8 = 0 := g.child.aligned

theorem Geometry.writeValid (g : Geometry profile p) : p.stackWrite.Valid := by
  have r := g.stackValid
  change p.frame.toNat + (16 + profile.stack) ≤ 2^64 at r
  change p.frame.toNat + 16 ≤ 2^64
  omega

theorem writable_readable (profile : Profile) {v : Address} (write : p.stackWrite.Contains v) :
    (p.stackRead profile).Contains v := by
  obtain ⟨lo,hi⟩ := write
  refine ⟨lo,?_⟩
  change v.toNat < p.frame.toNat + 16 at hi
  change v.toNat < p.frame.toNat + (16 + profile.stack)
  omega

theorem Geometry.stateInside (g : Geometry profile p) {d : Nat} (fit : d+8 ≤ p.extent) :
    inside p.stateRegion (p.state + BitVec.ofNat 64 d) 8 :=
  inside_offset g.stateValid fit (by decide)

theorem Geometry.stackInside (g : Geometry profile p) {d : Nat} (fit : d+8 ≤ 16) :
    inside p.stackWrite (p.frame + BitVec.ofNat 64 d) 8 :=
  inside_offset g.writeValid fit (by decide)

theorem Geometry.stackMem (g : Geometry profile p) {d : Nat} (fit : d+8 ≤ 16)
    (i : Nat) (hi : i < 8) :
    p.stackWrite.Contains (p.frame + BitVec.ofNat 64 d + BitVec.ofNat 64 i) :=
  offset_in g.writeValid (g.stackInside fit) hi

theorem Geometry.frameMod (g : Geometry profile p) :
    p.frame.toNat % 16 = p.sp.toNat % 16 := by
  have h := g.nonWrapping
  rw [Buffers.frame,BitVec.toNat_sub_of_le h]
  change (p.sp.toNat - 16) % 16 = _
  omega

theorem Geometry.codeSafe (g : Geometry profile p) (v : Address)
    (hit : (p.code profile).Contains v) : ¬ allowed p v := by
  rintro (st|stack)
  · exact g.stateApart (p.code profile) (by simp) v st hit
  · exact g.outerStack (p.code profile) (by simp) v (writable_readable _ stack) hit

theorem Geometry.inputSafe (g : Geometry profile p) {v : Address}
    (hit : p.offsetRegion.Contains v ∨ p.errorRegion.Contains v) : ¬ allowed p v := by
  rintro (st|stack)
  · exact hit.elim (g.child.argumentsApart v st) (g.stateApart p.errorRegion (by simp) v st)
  · have s := writable_readable profile stack
    exact hit.elim (fun off => g.offsetApart (p.stackRead profile) (by simp) _ off s)
      (fun err => g.errorApart (p.stackRead profile) (by simp) _ err s)

theorem Links.targets {l child heap : Load profile} (r : Links l child heap p)
    (linked : l.linkedEntry = (linkMap profile).entry) :
    child.actualEntry = p.entry + distance profile ∧ continuation child = p.entry + resume profile := by
  rw [r.parent,child.entryIdentity,l.entryIdentity,r.dest,r.same,linked]
  unfold continuation
  rw [child.callIdentity,r.branch,r.same]
  cases profile <;> (simp only [linkMap,distance,resume,Profile.callLength]; bv_omega)

end Quic.StreamResetLocal.Registered
