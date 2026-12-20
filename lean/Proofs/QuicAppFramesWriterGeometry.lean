import Proofs.QuicAppFramesWriterArea

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid submem subinside)

variable {p : Profile} {b : Buffers} {calls : Calls p} {layout : WriterMap p}
    {l : Load p} {s : State} {job : Stream}

theorem writerLocation (located : Located l calls b) (layout : WriterMap p)
    (text : WriterText b calls layout) (s : State) (job : Stream) :
    StreamOut.Registered.Located (calls (writerSite p)) layout.calls (writer b calls layout s job) :=
  ⟨Call.stream.target located,rfl,text.child⟩

theorem Geometry.writerRet (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (located : Located l calls b) (bound : Resolved l calls) :
    (b.code p).Contains (continuation (calls (writerSite p))) := by
  change (b.code p).Contains (continuation (calls (Call.stream.index p)))
  rw [Call.afterCall _ linked located bound]
  exact offset_in g.code (includes (Nat.le_refl (fetchImage p).length))
    (Call.stream.coordinate p).2.2.2

theorem Geometry.writerBelow (g : Geometry p b) :
    StreamOut.Registered.writable p ≤ (childSP p b).toNat := by
  have h := g.below
  have := g.fp_nat
  unfold writable depth at h
  rw [childSP,g.nested_sp]
  omega

theorem Geometry.writerInside (g : Geometry p b) :
    let w := writer b calls layout s job
    inside (b.stack p) (w.stack p).base (w.stack p).size :=
  subinside (Geometry.scratchStack p b) (g.writerStack (calls := calls)
    (layout := layout) (s := s) (job := job)).1

theorem Geometry.writerRegions (g : Geometry p b) (text : WriterText b calls layout)
    (room : s.wire.length ≤ b.q.room) (job : Stream) :
    let w := writer b calls layout s job
    ∀ r ∈ w.regions p, r.Valid := by
  intro w r mem
  simp only [StreamOut.Registered.Buffers.regions,StreamOut.Registered.Buffers.exclusive,
    StreamOut.Registered.Buffers.inputs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl)
  · exact g.state
  · exact g.record
  · exact (g.writerWire (calls := calls) (layout := layout) (job := job) room).1
  · exact subvalid g.stack (g.localInside (off := writerOffset p + 40) (n := 8) (by cases p <;> decide) (by decide))
  · exact subvalid g.stack (g.writerInside (calls := calls) (layout := layout) (s := s) (job := job))
  · exact text.valid
  · exact subvalid g.stack (g.localInside (off := writerOffset p) (n := 40) (by cases p <;> decide) (by decide))

theorem Geometry.writerSeparation (g : Geometry p b) (text : WriterText b calls layout)
    (room : s.wire.length ≤ b.q.room) (job : Stream) :
    let w := writer b calls layout s job
    (w.exclusive p).Pairwise Region.Disjoint ∧
      ∀ r ∈ w.exclusive p, ∀ a ∈ w.code p :: w.inputs, r.Disjoint a := by
  intro w
  have st : inside (b.stack p) (w.stack p).base (w.stack p).size :=
    g.writerInside (calls := calls) (layout := layout) (s := s) (job := job)
  have stack (v : Address) (h : (w.stack p).Contains v) := submem st h
  have wire : ∀ v, w.wire.Contains v → b.wire.Contains v :=
    (g.writerWire (calls := calls) (layout := layout) (job := job) room).2
  have counts (v : Address) (h : w.counts.Contains v) :=
    submem (g.localInside (off := writerOffset p + 40) (n := 8) (by cases p <;> decide) (by decide)) h
  have args (v : Address) (h : w.args.Contains v) :=
    submem (g.localInside (off := writerOffset p) (n := 40) (by cases p <;> decide) (by decide)) h
  have stateStack : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have stackEnd : (w.stack p).base.toNat + (w.stack p).size = (b.fp p).toNat :=
    (g.writerStack (calls := calls) (layout := layout) (s := s) (job := job)).2
  have argPos : w.args.base.toNat = (b.fp p).toNat + (bodyStart p + writerOffset p) :=
    g.localFit (off := writerOffset p) (by cases p <;> decide)
  have pos : w.counts.base.toNat = (b.fp p).toNat + (bodyStart p + (writerOffset p + 40)) :=
    g.localFit (off := writerOffset p + 40) (by cases p <;> decide)
  have ca : w.counts.Disjoint w.args := by
    intro v h hit
    have : w.args.size = 40 := rfl
    simp only [Region.Contains] at h hit
    omega
  have cs : w.counts.Disjoint (w.stack p) := by
    intro v h hit
    simp only [Region.Contains] at h hit
    omega
  have sa : (w.stack p).Disjoint w.args := by
    intro v h hit
    simp only [Region.Contains] at h hit
    omega
  constructor
  · simp only [StreamOut.Registered.Buffers.exclusive,List.pairwise_cons,
      List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro _ (rfl|rfl|rfl|rfl) v r hit
      · exact g.recordState v hit r
      · exact g.stateWire v r (wire v hit)
      · exact stateStack v r (counts v hit)
      · exact stateStack v r (stack v hit)
    · rintro _ (rfl|rfl|rfl) v r hit
      · exact g.recordWire v r (wire v hit)
      · exact g.recordStack v r (counts v hit)
      · exact g.recordStack v r (stack v hit)
    · rintro _ (rfl|rfl) v wv hit
      · exact g.wireStack v (wire v wv) (counts v hit)
      · exact g.wireStack v (wire v wv) (stack v hit)
    · rintro _ rfl;exact cs
    · simp
  · intro r mem u hu
    simp only [StreamOut.Registered.Buffers.exclusive,StreamOut.Registered.Buffers.inputs,
      List.mem_cons,List.not_mem_nil,or_false] at mem hu
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl <;> intro v hit other
    · exact text.state v hit other
    · exact stateStack v hit (args v other)
    · exact text.packet v hit other
    · exact g.recordStack v hit (args v other)
    · exact text.wire v (wire v hit) other
    · exact g.wireStack v (wire v hit) (args v other)
    · exact text.stack v (counts v hit) other
    · exact ca v hit other
    · exact text.stack v (stack v hit) other
    · exact sa v hit other

def StreamSlot (job : Stream) := Slot.assigned job.source job.flags job.losses

theorem Geometry.writerLayout (g : Geometry p b) (hx : StreamSlot job ∈ b.slots) :
    ∃ l : StreamIndex.Layout (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 (b.streamOffset job.source.slot)),
      l.stream.stateBase = b.arena ∧ l.stream.stateSize = b.q.arena ∧
      l.index.toNat = job.source.slot.toNat ∧
      ∃ i < l.stream.connectionCount, b.connOffset = 1480 + 2520*i := by
  obtain ⟨l,base,size⟩ := g.layout _ hx
  have index : (BitVec.ofNat 64 job.source.slot.toNat).toNat = job.source.slot.toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := UInt32.toNat_lt job.source.slot;omega)]
  obtain ⟨count,_,bound,pos,_,i,hi,offset⟩ := g.table
  have tab : (BitVec.ofNat 64 b.table).toNat = b.table := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold StreamAt.tableOffset at pos;omega)]
  have ct : l.connectionCount = count := by
    have p := l.tablePosition.symm.trans (tab.trans pos)
    unfold StreamAt.tableOffset at p
    omega
  have loc : BitVec.ofNat 64 (b.streamOffset job.source.slot) =
      StreamAt.result (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 job.source.slot.toNat) := by
    rw [StreamAt.result,tab,index];rfl
  exact ⟨⟨_,l,loc⟩,base,size,index,i,by change i < l.connectionCount;rw [ct];exact hi,offset⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

theorem Geometry.writerGeometry (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (located : Located l calls b) (bound : Resolved l calls) (text : WriterText b calls layout)
    (room : s.wire.length ≤ b.q.room) (slots : s.gate.referenceCount.toNat ≤ AddRef.capacity)
    (hx : StreamSlot job ∈ b.slots) :
    StreamOut.Registered.Geometry p (writer b calls layout s job) := by
  have ret := g.writerRet linked located bound
  have sep := g.writerSeparation text room job
  obtain ⟨sent,off,count,ranges,ordered⟩ := g.streams job.source job.flags job.losses hx
  refine ⟨Nat.mod_lt _ (by decide),g.conn,g.connStart,rfl,g.streamEnd (x := StreamSlot job) hx,g.writerLayout (job := job) hx,
    sent,off,slots,count,ranges,ordered,g.connAlign,?_,g.nested_aligned,g.writerBelow,
    g.writerRegions text room job,sep.1,sep.2,text.separate _ ret,?_,text.childEntry,text.distinct⟩
  · intro v mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact g.aligned b.arena (by simp)
    · change (b.stream (StreamSlot job).index).toNat % 8 = 0
      obtain ⟨n,_,_,pos,_⟩ := g.table
      rw [g.streamNat (x := StreamSlot job) hx,Buffers.streamOffset,pos,StreamAt.tableOffset]
      have := g.aligned b.arena (by simp)
      omega
    · exact g.localAlign (off := writerOffset p) (by cases p <;> decide) (by cases p <;> decide)
    · exact g.aligned b.packet (by simp)
    · exact g.alignedOutput _
    · exact g.localAlign (off := writerOffset p + 40) (by cases p <;> decide) (by cases p <;> decide)
  · intro k used eq
    apply text.outside k used
    change layout.child k = continuation (calls (writerSite p)) at eq
    rw [eq];exact ret

end Quic.AppFrames.Registered
