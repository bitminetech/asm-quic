import Proofs.QuicPacketBuildFrameExtent
import Proofs.QuicPacketBuildSite
import Expected.QuicPacketBuildFrameLayout
import Proofs.QuicPacketBuildNested
import Proofs.QuicPacketBuildBranch
import Proofs.QuicPacketBuildWire

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)

variable {p : Profile} {b : Buffers} {n : Nat}
variable {r : Address} {targets : FrameTargets}

set_option maxHeartbeats 2500000

theorem Geometry.framesRegions (g : Geometry p b) (text : FramesText p b targets)
    (room : n ≤ 1184) :
    ∀ z ∈ (frameBuf p b n r targets).regions p, z.Valid := by
  intro z mem
  simp only [FramesOut.Registered.Buffers.regions,FramesOut.Registered.Buffers.exclusive,
    FramesOut.Registered.Buffers.inputs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl)
  · exact g.state
  · exact g.record
  · exact g.wire
  · exact subvalid g.scratch g.framesOut
  · exact subvalid g.scratch (g.framesStack (r := r) (targets := targets) (n := n))
  · exact text.valid
  · exact subvalid g.scratch g.framesIn

theorem Geometry.framesSeparation (g : Geometry p b) (text : FramesText p b targets)
    (room : n ≤ 1184) :
    let w := frameBuf p b n r targets
    (w.exclusive p).Pairwise Region.Disjoint ∧
      ∀ r ∈ w.exclusive p, ∀ a ∈ w.code p :: w.inputs, r.Disjoint a := by
  intro w
  have st : inside (b.scratch p) (w.stack p).base (w.stack p).size :=
    g.framesStack (r := r) (targets := targets) (n := n)
  have stack (v : Address) (h : (w.stack p).Contains v) :=
    submem (Geometry.scratchStack p b) (submem st h)
  have wire (v : Address) (h : w.wire.Contains v) : b.wire.Contains v := h
  have counts (v : Address) (h : w.counts.Contains v) :=
    submem (Geometry.scratchStack p b) (submem g.framesOut h)
  have args (v : Address) (h : w.args.Contains v) :=
    submem (Geometry.scratchStack p b) (submem g.framesIn h)
  have stateStack : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have stateRecord : b.state.Disjoint b.record := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have ca : w.counts.Disjoint w.args :=
    fun v h k => g.framesInOut (r := r) (targets := targets) (n := n) v k h
  have cs : w.counts.Disjoint (w.stack p) :=
    g.framesLower (r := r) (targets := targets) (n := n) (i := 24) (len := 8) (by decide)
  have sa : (w.stack p).Disjoint w.args :=
    fun v h k => g.framesLower (r := r) (targets := targets) (n := n) (i := 0) (len := 24)
      (by decide) v k h
  constructor
  · simp only [FramesOut.Registered.Buffers.exclusive,List.pairwise_cons,
      List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro _ (rfl|rfl|rfl|rfl) v r hit
      · exact stateRecord v r hit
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
    simp only [FramesOut.Registered.Buffers.exclusive,FramesOut.Registered.Buffers.inputs,
      List.mem_cons,List.not_mem_nil,or_false] at mem hu
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl <;> intro v hit other
    · exact text.state v hit other
    · exact stateStack v hit (args v other)
    · exact (text.fixed v other).2.1 hit
    · exact g.recordStack v hit (args v other)
    · exact (text.fixed v other).2.2.1 (wire v hit)
    · exact g.wireStack v (wire v hit) (args v other)
    · exact (text.fixed v other).2.2.2 (submem g.framesOut hit)
    · exact ca v hit other
    · exact (text.fixed v other).2.2.2 (submem st hit)
    · exact sa v hit other

theorem Geometry.framesGeometry (g : Geometry p b) (text : FramesText p b targets)
    (room : n ≤ 1184) 
    (ret : r = b.entry + BitVec.ofNat 64 (Call.frames.next p)) :
    FramesOut.Registered.Geometry p (frameBuf p b n r targets) := by
  have hot : (b.code p).Contains r := by
    rw [ret]
    exact g.site (d := Call.frames.next p) (Call.frames.coordinate p).2.2.2
  obtain ⟨apart,sep⟩ := g.framesSeparation (r := r) text room
  refine ⟨room,g.tag,g.space,g.crypto,g.extent,g.now,g.received,?_,g.conn,g.connStart,g.table,g.unique,
    g.layout,g.streams,?_,g.connAlign,?_,g.nested_aligned,?_,g.framesRegions text room,apart,sep,
    fun h => text.outer _ h hot,fun k hk eq => text.separate k hk (by change targets k = r at eq;rw [eq];exact hot),
    text.child,text.distinct⟩
  · intro first rest h
    have v := g.ranges first rest h
    exact ⟨room,v.clock,v.id,v.arrival,v.first,v.count,v.order⟩
  · change b.gate.referenceCount.toNat ≤ AddRef.capacity
    rw [g.emptyRefs];decide
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact g.aligned b.arena (by simp)
    · exact g.sharedAlign (i := 0) (by decide) (by decide)
    · exact g.aligned b.packet (by simp)
    · exact g.aligned b.output (by simp)
    · exact g.sharedAlign (i := 24) (by decide) (by decide)
  · change FramesOut.Registered.writable p ≤ (b.fp p - BitVec.ofNat 64 p.stack).toNat
    rw [g.nested_sp]
    have := g.childDepth
    unfold depth at this
    omega

end Quic.PacketBuild.Registered
