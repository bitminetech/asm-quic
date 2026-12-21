import Proofs.QuicFramesOutAppExtent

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

variable {r : Address} {targets : ApplicationTargets}


set_option maxHeartbeats 2500000

theorem Geometry.appRegions (g : Geometry p b) (text : AppText p b targets)
    (room : b.start+q.app.wire.length ≤ 1184) :
    ∀ z ∈ (appBuf p b q r targets).regions p, z.Valid := by
  intro z mem
  simp only [AppFrames.Registered.Buffers.regions,AppFrames.Registered.Buffers.exclusive,
    AppFrames.Registered.Buffers.inputs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl)
  · exact g.state
  · exact g.record
  · exact subvalid g.wire (g.appWire (r := r) (targets := targets) room)
  · exact subvalid g.scratch g.appOut
  · exact subvalid g.scratch (g.appStack (r := r) (targets := targets) (q := q))
  · exact text.valid
  · exact subvalid g.scratch g.appIn

theorem Geometry.appSeparation (g : Geometry p b) (text : AppText p b targets)
    (room : b.start+q.app.wire.length ≤ 1184) :
    let w := appBuf p b q r targets
    (w.exclusive p).Pairwise Region.Disjoint ∧
      ∀ r ∈ w.exclusive p, ∀ a ∈ w.code p :: w.inputs, r.Disjoint a := by
  intro w
  have st : inside (b.scratch p) (w.stack p).base (w.stack p).size :=
    g.appStack (r := r) (targets := targets) (q := q)
  have stack (v : Address) (h : (w.stack p).Contains v) :=
    submem (Geometry.scratchStack p b) (submem st h)
  have wire (v : Address) (h : w.wire.Contains v) :=
    submem (g.appWire (r := r) (targets := targets) room) h
  have counts (v : Address) (h : w.counts.Contains v) :=
    submem (Geometry.scratchStack p b) (submem g.appOut h)
  have args (v : Address) (h : w.args.Contains v) :=
    submem (Geometry.scratchStack p b) (submem g.appIn h)
  have stateStack : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have stateRecord : b.state.Disjoint b.record := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have ca : w.counts.Disjoint w.args :=
    fun v h k => g.appInOut (r := r) (targets := targets) (q := q) v k h
  have cs : w.counts.Disjoint (w.stack p) :=
    g.appLower (r := r) (targets := targets) (q := q) (i := 32) (n := 8) (by decide)
  have sa : (w.stack p).Disjoint w.args :=
    fun v h k => g.appLower (r := r) (targets := targets) (q := q) (i := 0) (n := 32)
      (by decide) v k h
  constructor
  · simp only [AppFrames.Registered.Buffers.exclusive,List.pairwise_cons,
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
    simp only [AppFrames.Registered.Buffers.exclusive,AppFrames.Registered.Buffers.inputs,
      List.mem_cons,List.not_mem_nil,or_false] at mem hu
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl <;> intro v hit other
    · exact text.state v hit other
    · exact stateStack v hit (args v other)
    · exact (text.fixed v other).2.1 hit
    · exact g.recordStack v hit (args v other)
    · exact (text.fixed v other).2.2.1 (wire v hit)
    · exact g.wireStack v (wire v hit) (args v other)
    · exact (text.fixed v other).2.2.2.2 (submem g.appOut hit)
    · exact ca v hit other
    · exact (text.fixed v other).2.2.2.2 (submem st hit)
    · exact sa v hit other

theorem Geometry.appGeometry (g : Geometry p b) (text : AppText p b targets)
    (room : b.start+q.app.wire.length ≤ 1184) (cap : q.app.gate.referenceCount.toNat ≤ AddRef.capacity)
    (ret : r = b.entry + BitVec.ofNat 64 (Call.application.next p)) :
    AppFrames.Registered.Geometry p (appBuf p b q r targets) := by
  have hot : (b.code p).Contains r := by
    rw [ret]
    exact regionByte g.code (Call.application.coordinate p).2.2.2
  obtain ⟨apart,sep⟩ := g.appSeparation (r := r) text room
  refine ⟨Nat.mod_lt _ (by decide),g.conn,g.connStart,g.table,g.unique,g.layout,g.streams,
    cap,g.connAlign,?_,g.nested_aligned,?_,g.appRegions text room,apart,sep,
    fun h => text.outer _ h hot,fun k hk eq => text.separate k hk (by change targets k = r at eq;rw [eq];exact hot),
    text.child,text.distinct⟩
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact g.aligned b.arena (by simp)
    · exact g.sharedAlign (i := 0) (by decide) (by decide)
    · exact g.aligned b.packet (by simp)
    · exact g.appAligned room
    · exact g.sharedAlign (i := 32) (by decide) (by decide)
  · change AppFrames.Registered.writable p ≤ (b.fp p - BitVec.ofNat 64 p.stack).toNat
    rw [g.nested_sp]
    have := g.childDepth
    unfold depth at this
    omega

end Quic.FramesOut.Registered
