import Expected.QuicFramesOutAckCall
import Proofs.QuicFramesOutAckExtent
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}


variable {r : Address}

theorem Geometry.ackGeometry (g : Geometry p b) (code : AckText p b)
    (ret : r = b.entry + BitVec.ofNat 64 (Call.ack.next p)) :
    AckFrame.Registered.Geometry p (ackBuffers p b r) := by
  have hot : (b.code p).Contains r := by
    rw [ret]
    exact regionByte g.code (Call.ack.coordinate p).2.2.2
  have low := g.childDepth
  have depth := ackDepth p
  have state : b.state.Disjoint (b.scratch p) :=
    fun v h k => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v h
      (submem (Geometry.scratchStack p b) k)
  have wire : b.wire.Disjoint (b.scratch p) :=
    fun v h k => g.wireStack v h (submem (Geometry.scratchStack p b) k)
  have fixed : (b.scratch p).Disjoint (ackText p b) :=
    fun v h k => (code.fixed v k).2.2.2.2 h
  refine ⟨g.aligned b.output (by simp),g.sharedAlign (by decide) (by decide),?_,
    g.sharedAlign (by decide) (by decide),g.nested_aligned,?_,?_,?_,?_,
    fun h => code.outer _ h hot,?_,fun _ => code.put,?_⟩
  · change b.sprec.toNat % 8 = 0
    simpa using g.spaceAligned (i := 0) (by decide) (by decide)
  · change AckFrame.Registered.writable p ≤ (childSP p b).toNat
    rw [childSP,g.nested_sp]
    omega
  · intro reg h
    simp only [AckFrame.Registered.Buffers.regions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact subvalid g.scratch g.ackOut
    · exact g.wire
    · exact subvalid g.scratch (g.ackStack r)
    · exact code.valid
    · exact subvalid g.scratch g.ackIn
    · exact subvalid g.state g.spaceRange
  · simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,false_implies,implies_true,and_true]
    exact ⟨⟨fun v h k => wire v k (submem g.ackOut h),g.ackLower (i := 24) (by decide) r,
        fun v h k => fixed v (submem g.ackOut h) k⟩,
      ⟨fun v h k => wire v h (submem (g.ackStack r) k),fun v h k => (code.fixed v k).2.2.1 h⟩,
      fun v h k => fixed v (submem (g.ackStack r) h) k,trivial,.nil⟩
  · intro src hs dst hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs hd
    rcases hs with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl
    · exact g.ackInOut r
    · exact fun v h k => wire v k (submem g.ackIn h)
    · exact g.ackLower (i := 0) (by decide) r
    · exact fun v h k => fixed v (submem g.ackIn h) k
    · exact fun v h k => state v (submem g.spaceRange h) (submem g.ackOut k)
    · exact fun v h k => g.stateWire v (submem g.spaceRange h) k
    · exact fun v h k => state v (submem g.spaceRange h) (submem (g.ackStack r) k)
    · exact fun v h k => code.state v (submem g.spaceRange h) k
  · intro k eq
    change b.child .varint = r at eq
    exact g.childEntry _ (Call.closeValue.present p) (eq.symm ▸ hot)
  · intro i j _
    cases i; cases j; rfl

end Quic.FramesOut.Registered
