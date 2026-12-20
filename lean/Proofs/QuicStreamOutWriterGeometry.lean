import Proofs.QuicStreamOutWriterArea

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid submem subinside)

variable {p : Profile} {b : Buffers} {calls : Calls p} {layout : WriterMap p}
    {l : Load p} {s : State} {job : Transfer}

theorem writerLocation (located : Located l calls b) (layout : WriterMap p)
    (text : WriterText b calls layout) (s : State) (job : Transfer) :
    StreamFrame.Registered.Located (calls (writerSite p)) layout.calls (writer b calls layout s job) :=
  ⟨Call.data.target located,rfl,text.child⟩

theorem Geometry.writerRet (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (located : Located l calls b) (bound : Resolved l calls) :
    (b.code p).Contains (continuation (calls (writerSite p))) := by
  change (b.code p).Contains (continuation (calls (Call.data.index p)))
  rw [Call.afterCall _ linked located bound]
  exact offset_in g.code (includes (Nat.le_refl (fetchImage p).length))
    (Call.data.coordinate p).2.2.2

theorem Geometry.writerBelow (g : Geometry p b) :
    StreamFrame.Registered.writable p ≤ (childSP p b).toNat := by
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
    (room : s.wire.length ≤ b.q.room) (job : Transfer) :
    let w := writer b calls layout s job
    ∀ r ∈ w.regions p, r.Valid := by
  intro w r mem
  simp only [StreamFrame.Registered.Buffers.regions,StreamFrame.Registered.Buffers.exclusive,
    StreamFrame.Registered.Buffers.inputs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · exact g.record
  · exact (g.writerWire (calls := calls) (layout := layout) (job := job) room).1
  · exact subvalid g.stack (g.localInside (off := 64) (n := 16) (by decide) (by decide))
  · exact subvalid g.stack (g.writerInside (calls := calls) (layout := layout) (s := s) (job := job))
  · exact text.valid
  · exact g.state
  · exact g.slot
  · exact subvalid g.stack (g.localInside (off := 0) (n := 64) (by decide) (by decide))

theorem Geometry.writerSeparation (g : Geometry p b) (text : WriterText b calls layout)
    (room : s.wire.length ≤ b.q.room) (job : Transfer) :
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
    submem (g.localInside (off := 64) (n := 16) (by decide) (by decide)) h
  have args (v : Address) (h : w.args.Contains v) :=
    submem (g.localInside (off := 0) (n := 64) (by decide) (by decide)) h
  have stateStack : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have stackEnd : (w.stack p).base.toNat + (w.stack p).size = (b.fp p).toNat :=
    (g.writerStack (calls := calls) (layout := layout) (s := s) (job := job)).2
  have argPos : w.args.base.toNat = (b.fp p).toNat + (bodyStart p + 0) :=
    g.localFit (off := 0) (by decide)
  have pos : w.counts.base.toNat = (b.fp p).toNat + (bodyStart p + 64) :=
    g.localFit (off := 64) (by decide)
  have ca : w.counts.Disjoint w.args := by
    intro v h hit
    have : w.args.size = 64 := rfl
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
  · simp only [StreamFrame.Registered.Buffers.exclusive,List.pairwise_cons,
      List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨?_,?_,?_,?_⟩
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
    simp only [StreamFrame.Registered.Buffers.exclusive,StreamFrame.Registered.Buffers.inputs,
      List.mem_cons,List.not_mem_nil,or_false] at mem hu
    rcases mem with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;> intro v hit other
    · exact text.packet v hit other
    · exact g.recordState v hit other
    · exact g.recordState v hit (submem g.streamRange other)
    · exact g.recordStack v hit (args v other)
    · exact text.wire v (wire v hit) other
    · exact g.stateWire v other (wire v hit)
    · exact g.stateWire v (submem g.streamRange other) (wire v hit)
    · exact g.wireStack v (wire v hit) (args v other)
    · exact text.stack v (counts v hit) other
    · exact stateStack v other (counts v hit)
    · exact stateStack v (submem g.streamRange other) (counts v hit)
    · exact ca v hit other
    · exact text.stack v (stack v hit) other
    · exact stateStack v other (stack v hit)
    · exact stateStack v (submem g.streamRange other) (stack v hit)
    · exact sa v hit other

theorem Geometry.writerGeometry (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (located : Located l calls b) (bound : Resolved l calls) (text : WriterText b calls layout)
    (room : s.wire.length ≤ b.q.room) (job : Transfer) :
    StreamFrame.Registered.Geometry p (writer b calls layout s job) := by
  have ret := g.writerRet linked located bound
  have sep := g.writerSeparation text room job
  refine ⟨Nat.mod_lt _ (by decide),?_,g.connAlign,?_,g.nested_aligned,g.writerBelow,
    g.writerRegions text room job,sep.1,sep.2,text.separate _ ret,?_,text.childEntry,text.distinct⟩
  · change b.connOffset+2240 ≤ b.q.arena
    have := g.position
    have := g.conn
    have := g.streamEnd
    omega
  · intro v mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact g.aligned b.arena (by simp)
    · exact g.aligned b.stream (by simp)
    · exact g.localAlign (off := 0) (by decide) (by decide)
    · exact g.aligned b.packet (by simp)
    · exact g.alignedOutput _
    · exact g.localAlign (off := 64) (by decide) (by decide)
  · intro k used eq
    apply text.outside k used
    change layout.child k = continuation (calls (writerSite p)) at eq
    rw [eq];exact ret

end Quic.StreamOut.Registered
