import Expected.QuicOnClientHelloReader
import Proofs.QuicOnClientHelloConnection
import Proofs.QuicOnClientHelloRestore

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

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {m : Bytes}
  {lo hi : Address} {xs tail : Wire} {r : ReaderPlan p}

theorem readerPresent (p : Profile) : used p .params := by
  unfold used
  cases p <;> decide +kernel

theorem readerBase (loc : Located l calls b) :
    b.child .params = (calls (readerSite p)).actualEntry := by
  have h := loc.child (readerSite p)
  rw [show (callSite (readerSite p)).kind = .params by cases p <;> rfl] at h
  exact h

theorem readerBack (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    TPRead.Registered.continuation (calls (readerSite p)) =
      b.entry + BitVec.ofNat 64 (readerResume p) := by
  have back : (callSite (readerSite p)).edge.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (readerResume p) := by cases p <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  obtain ⟨_,site,slide⟩ := link (readerSite p)
  rw [TPRead.Registered.continuation,(calls _).callIdentity,site,slide,loc.entry,l.entryIdentity,
    entry,swap _ l.slide _,swap _ l.slide _,back]

theorem ReaderMap.located (h : ReaderMap calls r b)
    (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    TPRead.Registered.Located (calls (readerSite p)) r.calls (r.buffers b lo hi) :=
  ⟨readerBase loc,(readerBack loc link entry).symm,h.child⟩

theorem Geometry.readerReturn (g : Geometry p b) :
    (b.code p).Contains (b.entry + BitVec.ofNat 64 (readerResume p)) := by
  apply offset_in g.code (a := b.entry) (w := (b.code p).size)
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · change readerResume p < (fetchImage p).length
    cases p <;> decide +kernel

theorem Span.slice (h : Span b m lo (xs ++ tail)) :
    inside b.input lo xs.length := by
  have := h.last
  rw [List.length_append] at this
  exact ⟨h.lower,by simp only [Buffers.input];omega⟩

theorem Span.readerSize (h : Span b m lo (xs ++ tail)) (r : ReaderPlan p) :
    (r.buffers b lo (endOf lo xs)).input.size = xs.length := by
  change (endOf lo xs).toNat - lo.toNat = xs.length
  rw [h.endOf_nat,Nat.add_sub_cancel_left]

theorem Span.readerWire (h : Span b m lo (xs ++ tail)) (r : ReaderPlan p) :
    TPRead.Registered.incomingWire (r.buffers b lo (endOf lo xs)) m = xs := by
  rw [TPRead.Registered.incomingWire,h.readerSize]
  change TPRead.Registered.octets m lo.toNat xs.length = xs
  apply List.ext_getElem
  · simp [TPRead.Registered.octets]
  · intro i _ hi
    simp only [TPRead.Registered.octets,List.getElem_map,List.getElem_range]
    rw [h.byteAt i (by simp;omega),List.getElem_append_left hi]

theorem Geometry.readerBaseNat (g : Geometry p b) (r : ReaderPlan p) (lo hi : Address) :
    ((r.buffers b lo hi).stackBase p).toNat = (b.stackBase p).toNat := by
  have bound := g.below
  have sp := g.fp_nat
  unfold writable depth at bound
  rw [TPRead.Registered.Buffers.stackBase]
  change (b.fp p - BitVec.ofNat 64 p.stack - _).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,g.nested_sp,BitVec.toNat_ofNat];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),g.nested_sp,g.child_nat,depth,Nat.sub_sub]

theorem Geometry.readerStack (g : Geometry p b) (r : ReaderPlan p) (lo hi : Address) :
    inside (b.stack p) ((r.buffers b lo hi).stackBase p)
      (TPRead.Registered.writable p + p.stack) := by
  simp only [inside,Buffers.stack,g.readerBaseNat,writable,depth]
  omega

theorem Geometry.readerScratch (g : Geometry p b) (r : ReaderPlan p) (lo hi : Address) :
    inside (b.scratch p) ((r.buffers b lo hi).stackBase p) (TPRead.Registered.writable p) := by
  simp only [inside,Buffers.scratch,g.readerBaseNat,writable,depth]
  omega

theorem ReaderMap.geometry (h : ReaderMap calls r b) (g : Geometry p b)
    (span : Span b m lo (xs ++ tail)) :
    TPRead.Registered.Geometry p (r.buffers b lo (endOf lo xs)) := by
  let z := r.buffers b lo (endOf lo xs)
  have sub : inside b.input z.start z.input.size := by
    rw [show z.input.size = xs.length from span.readerSize r]
    exact span.slice
  have stk := g.readerStack r lo (endOf lo xs)
  have valid : z.input.Valid := subvalid g.input sub
  have stack : (z.stack p).Valid := subvalid g.stack stk
  have a : z.record.Disjoint z.input := fun v hv hw =>
    g.recordApart (r := b.input) (by simp) v hv (submem sub hw)
  have c : z.record.Disjoint (z.stack p) := fun v hv hw =>
    g.recordApart (r := b.stack p) (by simp) v hv (submem stk hw)
  have d : z.input.Disjoint (z.stack p) := fun v hv hw =>
    g.inputApart (r := b.stack p) (by simp) v (submem sub hv) (submem stk hw)
  have i : z.input.Disjoint (z.code p) := fun v hv hw => h.input v (submem sub hv) hw
  have j : (z.stack p).Disjoint (z.code p) := fun v hv hw => h.stack v (submem stk hv) hw
  refine ⟨?_,g.connectionAlign,g.nested_aligned,?_,?_,?_,
    h.text _ g.readerReturn,?_,h.outside,h.distinct⟩
  · change lo.toNat ≤ (endOf lo xs).toNat
    rw [span.endOf_nat];omega
  · have := g.below
    unfold writable depth at this
    change _ ≤ (b.fp p - BitVec.ofNat 64 p.stack).toNat
    rw [g.nested_sp,g.fp_nat];omega
  · intro q hq
    simp only [TPRead.Registered.Buffers.regions,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact g.record
    · exact valid
    · exact stack
    · exact h.valid
  · change [z.record,z.input,z.stack p,z.code p].Pairwise Region.Disjoint
    simp [List.pairwise_cons]
    exact ⟨⟨a,c,h.record⟩,⟨d,i⟩,j⟩
  · intro k used eq
    change r.child k = b.entry + BitVec.ofNat 64 (readerResume p) at eq
    apply h.apart k used
    rw [eq];exact g.readerReturn

end Quic.OnClientHello.Registered
