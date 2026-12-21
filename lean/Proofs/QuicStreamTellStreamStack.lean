import Proofs.QuicStreamTellHandleWindow
import Proofs.QuicStreamTellListWrite

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {p : Profile} {b : Buffers} {l inner : Load p} {calls : Calls p}

def handleGap : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 240
  | .linuxRV => 320
  | _ => 192

theorem InnerLink.relocate (h : InnerLink inner calls) (loc : Located l calls b)
    (binding : Resolved l calls) (i : Fin 5) :
    inner.slide = (calls (streamSite p i)).slide ∧
    inner.actualEntry = b.child .streamHandle - BitVec.ofNat 64 (handleGap p) ∧
    inner.actualCall = b.child .streamHandle + BitVec.ofNat 64 (StreamHandle.Linked.calleeCall p) := by
  have outer := loc.child (streamSite p i)
  have fields := binding (streamSite p i)
  obtain ⟨kind,entry,_,_⟩ := streamWindow p i
  have slide := h.slide.trans (binding _).2.2
  have delta : StreamHandle.Linked.calleeEntry p + BitVec.ofNat 64 (handleGap p) =
      StreamHandle.Linked.entry p := by cases p <;> rfl
  rw [kind, (calls _).entryIdentity,fields.1,entry,fields.2.2] at outer
  rw [inner.entryIdentity,inner.callIdentity,h.entry,h.site,slide,outer]
  refine ⟨fields.2.2.symm,?_,?_⟩
  · rw [← delta,BitVec.add_assoc (StreamHandle.Linked.calleeEntry p),BitVec.add_comm (BitVec.ofNat 64 (handleGap p)) l.slide,← BitVec.add_assoc,BitVec.add_sub_cancel]
  · rw [BitVec.add_assoc,BitVec.add_comm _ l.slide,← BitVec.add_assoc]

def handleFrame (p : Profile) (b : Buffers) := childSP p b - 32

theorem Geometry.childLower (g : Geometry p b) : 32 ≤ (childSP p b).toNat := by
  have := g.below
  have bound : 32+p.stack ≤ depth p := by cases p <;> decide
  unfold writable at *
  rw [childSP,g.nested_sp,g.fp_nat]
  omega

theorem Geometry.handleNat (g : Geometry p b) :
    (handleFrame p b).toNat = (childSP p b).toNat - 32 := by
  have h : (32 : Address) ≤ childSP p b := g.childLower
  rw [handleFrame,BitVec.toNat_sub_of_le h];rfl

theorem Geometry.handleScratch (g : Geometry p b) :
    inside (b.scratch p) (handleFrame p b) (32+p.stack) := by
  have := g.below
  have bound : 32+p.stack ≤ depth p := by cases p <;> decide
  simp only [inside,Buffers.scratch,g.handleNat,childSP,g.nested_sp,g.fp_nat,g.stack_nat]
  unfold writable at *
  omega

theorem Geometry.handleWord (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 32) :
    inside (b.scratch p) (handleFrame p b + BitVec.ofNat 64 d) 8 ∧
    (handleFrame p b + BitVec.ofNat 64 d).toNat+8 ≤ (b.fp p).toNat := by
  have ok : d+8 ≤ 32+p.stack := by omega
  have valid := subvalid g.scratch g.handleScratch
  refine ⟨subinside g.handleScratch (inside_offset valid ok (by decide)),?_⟩
  have eq : (handleFrame p b + BitVec.ofNat 64 d).toNat = (handleFrame p b).toNat+d :=
    offset_nat valid ok (by decide)
  have low := g.childLower
  rw [eq,g.handleNat,childSP,g.nested_sp]
  rw [childSP,g.nested_sp] at low
  omega

end Quic.StreamTell.Registered
