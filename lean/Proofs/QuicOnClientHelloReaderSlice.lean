import Proofs.QuicOnClientHelloReader

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subinside submem subvalid)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead (Wire)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {m t : Bytes}
  {lo hi : Address} {xs tail : Wire} {r : ReaderPlan p}

def readerDistance : Profile → Nat
  | .linuxRV => 5984
  | .linuxArm | .windowsArm | .macosArm => 7664
  | _ => 8320

theorem readerTarget (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    b.child .params = b.entry + (-BitVec.ofNat 64 (readerDistance p)) := by
  have target : (callSite (readerSite p)).entry =
      (linkMap p).entry + (-BitVec.ofNat 64 (readerDistance p)) := by cases p <;> rfl
  rw [readerBase loc,(calls _).entryIdentity,(link _).1,(link _).2.2,loc.entry,
    l.entryIdentity,entry,target,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm _ l.slide]

theorem Span.readerInside (h : Span b m lo (xs ++ tail)) :
    lo.toNat ≤ (endOf lo xs).toNat ∧
    inside b.input lo ((endOf lo xs).toNat - lo.toNat) := by
  rw [h.endOf_nat,Nat.add_sub_cancel_left]
  exact ⟨by omega,h.slice⟩

theorem Geometry.readerKept (g : Geometry p b) (r : ReaderPlan p) (lo hi : Address)
    {v : Address} (outside : untouched p b v) :
    TPRead.Registered.untouched p (r.buffers b lo hi) v :=
  ⟨outside.1,fun w => outside.2.1 (submem (g.readerScratch r lo hi) w)⟩

theorem Saved.reader {slots : List (Nat × Address)} (h : Saved p b m slots)
    (bounds : ∀ i x, (i,x) ∈ slots → i + 8 ≤ frame p) (g : Geometry p b)
    (kept : ∀ v : Address, TPRead.Registered.untouched p (r.buffers b lo hi) v →
      t v.toNat = m v.toNat) : Saved p b t slots := by
  constructor
  intro i x mem
  rw [← h.value i x mem]
  have fit := bounds i x mem
  have ok := g.frameFit fit
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  let v := cell p b i + BitVec.ofNat 64 j
  have pos : v.toNat = (cell p b i).toNat + j :=
    offset_nat (r := ⟨cell p b i,8⟩) ok (d := j) (w := 1) hj (by decide)
  have inStack : (b.stack p).Contains v := offset_in g.stack
    (g.frameRead (d := i) fit (by decide)) hj
  rw [← pos]
  apply kept
  refine ⟨fun hit => g.recordApart (r := b.stack p) (by simp) _ hit inStack,?_⟩
  have base := g.pos (i := i) (by omega)
  have room := g.below
  have fp := g.fp_nat
  unfold writable depth at room
  simp only [Region.Contains,TPRead.Registered.Buffers.scratch,g.readerBaseNat,g.child_nat,depth]
  omega

end Quic.OnClientHello.Registered
