import Expected.QuicStreamFrameReader
import Proofs.QuicStreamFrameStack
import Proofs.QuicStreamFrameBounds

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subinside submem subvalid)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem readerCoordinates (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    let child := calls (readerSite p)
    child.linkedEntry = StreamRead.linkedEntry p ∧ child.linkedCall = StreamRead.linkedCall p ∧
    child.actualEntry = b.child .payload ∧
    StreamRead.continuation child = b.entry + BitVec.ofNat 64 (readerNext p) := by
  obtain ⟨entry,site,slide⟩ := bound (readerSite p)
  have child := placed.child (readerSite p)
  have kind : (callSite (readerSite p)).kind = .payload := by cases p <;> rfl
  have off : (callSite (readerSite p)).edge.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (readerNext p) := by cases p <;> decide +kernel
  rw [kind] at child
  refine ⟨entry.trans (by cases p <;> rfl),site.trans (by cases p <;> rfl),child.symm,?_⟩
  dsimp only [StreamRead.continuation,StreamRead.address]
  rw [(calls _).callIdentity,site,slide,placed.entry,l.entryIdentity,linked,
    BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,off,
    BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

namespace Geometry
variable (g : Geometry p b)
include g

theorem localInside {off n : Nat} (fit : off + n ≤ 128) (pos : 0 < n) :
    inside (b.stack p) (localPtr p b off) n := by
  apply subinside (scratchStack p b)
  apply g.frameWord _ pos
  cases p <;> simp only [bodyStart,frame] <;> omega

theorem localAlign {off : Nat} (fit : off < 128) (aligned : off % 8 = 0) :
    (localPtr p b off).toNat % 8 = 0 := by
  have bound : bodyStart p + off + 1 ≤ frame p := by
    cases p <;> simp only [bodyStart,frame] <;> omega
  have offEq : (localPtr p b off).toNat = (b.fp p).toNat + (bodyStart p + off) :=
    offset_nat g.frameValid bound (by decide)
  have := g.fp_aligned
  rw [offEq]
  cases p <;> simp only [bodyStart] <;> omega

theorem childStack : inside (b.stack p) (childSP p b) p.stack := by
  have := g.below
  simp only [inside,Buffers.stack,childSP,g.nested_sp,g.fp_nat,g.stack_nat]
  unfold writable depth at *
  omega

theorem wireStack : b.wire.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem resumeInside : (b.code p).Contains (b.entry + BitVec.ofNat 64 (readerNext p)) := by
  have fit : readerNext p + 1 ≤ (b.code p).size := by
    change readerNext p + 1 ≤ (fetchImage p).length
    cases p <;> decide +kernel
  have eq : (b.entry + BitVec.ofNat 64 (readerNext p)).toNat = b.entry.toNat + readerNext p :=
    offset_nat g.code fit (by decide)
  simp only [Region.Contains,Buffers.code,eq] at *
  omega

theorem readerGeometry (h : representable b.q) (valid : (readerCode p b).Valid)
    (safe : b.wire.Disjoint (readerCode p b)) (apart : (b.code p).Disjoint (readerCode p b)) :
    StreamRead.Geometry p (readerKey p b h) := by
  have arg := g.localInside (off := 80) (n := 16) (by decide) (by decide)
  have ext := g.localInside (off := 96) (n := 24) (by decide) (by decide)
  have slot := g.separateReads b.wire (by simp [Buffers.exclusive]) b.slot (by simp [Buffers.inputs])
  have state := g.separateReads b.wire (by simp [Buffers.exclusive]) b.state (by simp [Buffers.inputs])
  refine ⟨g.wire,?_,?_,?_,apart _ g.resumeInside⟩
  · intro r mem
    simp only [StreamRead.readLoans,StreamRead.dataLoans,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact valid
    · exact g.slot
    · exact subvalid g.stack arg
    · exact subvalid g.stack ext
    · exact g.state
    · exact subvalid g.stack g.childStack
  · intro a mem
    simp only [readerKey,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact g.aligned _ (by simp)
    · exact g.localAlign (by decide) (by decide)
    · exact g.localAlign (by decide) (by decide)
    · exact g.aligned _ (by simp)
    · exact g.aligned _ (by simp)
  · intro r mem
    simp only [StreamRead.readLoans,StreamRead.dataLoans,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact safe
    · exact slot
    · exact fun v hit bad => g.wireStack v hit (submem arg bad)
    · exact fun v hit bad => g.wireStack v hit (submem ext bad)
    · exact state
    · exact fun v hit bad => g.wireStack v hit (submem g.childStack bad)

end Geometry

end Quic.StreamFrame.Registered
