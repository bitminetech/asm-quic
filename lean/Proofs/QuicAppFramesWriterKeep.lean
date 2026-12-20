import Proofs.QuicAppFramesWriterInputs
import Proofs.QuicAppFramesReturnedGate

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

open Quic.StreamFrame.Registered (address_add)

structure WriterResult (p : Profile) (b : Buffers) (calls : Calls p) (layout : WriterMap p)
    (q : State) (job : Stream) (t u : Bytes) : Prop where
  delivered : StreamOut.Registered.Delivery (writer b calls layout q job) (byteView t)
    (runStream b.q q job) 0 (wordAt u) (byteView u)
  keep : StreamOut.Registered.DataKeep p (writer b calls layout q job) t u
  gate : StreamOut.Registered.GateValues (writer b calls layout q job) u (runStream b.q q job).gate

variable {q : State} {i : Nat}

theorem writerResult
    (fixed : StreamOut.Fixed (StreamOut.Registered.finalState (writer b calls layout q job) t)
      (runStream b.q q job))
    (delivery : StreamOut.Registered.Delivery (writer b calls layout q job) (byteView t)
      (StreamOut.Registered.finalState (writer b calls layout q job) t) 0 (wordAt u) (byteView u))
    (keep : StreamOut.Registered.DataKeep p (writer b calls layout q job) t u)
    (gate : StreamOut.Registered.GateValues (writer b calls layout q job) u
      (StreamOut.Registered.finalState (writer b calls layout q job) t).gate) :
    WriterResult p b calls layout q job t u := by
  rw [fixed.gate] at gate
  refine ⟨⟨rfl,delivery.flags.trans (congrArg UInt64.toBitVec fixed.flags),
    delivery.sent.trans fixed.sent,delivery.charged.trans fixed.conn,?_,
    fun i hi => (delivery.packet i hi).trans (fixed.packet i hi),?_,?_,delivery.leading⟩,keep,gate⟩
  · rw [← fixed.losses];exact delivery.losses
  · rw [← fixed.wire];exact delivery.report
  · rw [← fixed.wire];exact delivery.output

theorem Geometry.childState (g : Geometry p b) (hx : StreamSlot job ∈ b.slots)
    {r : Region} (mem : r ∈ (writer b calls layout s job).changed) :
    inside b.state r.base r.size :=
  g.changedInside (writerChanges (calls := calls) (layout := layout) (s := s) hx mem)

theorem Geometry.writerPrior (g : Geometry p b) (room : q.wire.length ≤ b.q.room)
    (hx : StreamSlot job ∈ b.slots) (h : WriterResult p b calls layout q job t u) (hi : i < b.q.skip+q.wire.length) :
    u (address b.output i).toNat = t (address b.output i).toNat := by
  let w := writer b calls layout q job
  let v := address b.output i
  let n := b.q.skip + q.wire.length
  let d := n - n%8
  have hi' : i < n := hi
  have fit : i < b.wire.size := by change i < b.q.skip+b.q.room;omega
  have hit : b.wire.Contains v := offset_in g.wire (includes (Nat.le_refl b.wire.size)) fit
  by_cases live : w.wire.Contains v
  · have pos : 0 < w.wire.size := by unfold Region.Contains at live;omega
    have size : d+w.wire.size ≤ b.wire.size := by
      change n-n%8 + (n%8 + (b.q.room-q.wire.length)) ≤ b.q.skip+b.q.room
      unfold n;omega
    have base : w.wire.base.toNat = b.output.toNat+d := offset_nat g.wire size pos
    have addr : v.toNat = b.output.toNat+i := offset_nat g.wire (w := 1) fit (by decide)
    have low : d ≤ i := by have := live.1;omega
    have small : i-d < n%8 := by unfold d;omega
    have part : i-d < w.wire.size := by
      change i-d < n%8 + (b.q.room-q.wire.length)
      omega
    have before := h.delivered.leading (i-d) small
    have eq : address w.output (i-d) = v := by
      change address (address b.output d) _ = _
      rw [address_add,Nat.add_sub_of_le low]
    change byteView u (address w.output (i-d)) =
      byteView t (address w.output (i-d)) at before
    rw [eq] at before
    exact congrArg UInt8.ofBitVec before
  · exact h.keep v ⟨fun _ hr x => g.stateWire v (submem (g.childState (calls := calls) (layout := layout) (s := q) hx hr) x) hit,
      fun x => g.recordWire _ x hit,live,
      fun x => g.wireStack _ hit (submem (g.localInside (off := writerOffset p+40) (n := 8)
        (by cases p <;> decide) (by decide)) x),
      fun x => g.wireStack _ hit (submem (Geometry.scratchStack _ _)
        (submem (g.writerScratch (calls := calls) (layout := layout) (s := q) (job := job)) x))⟩

theorem Geometry.writerOutside (g : Geometry p b) (room : q.wire.length ≤ b.q.room)
    (hx : StreamSlot job ∈ b.slots) (h : WriterResult p b calls layout q job t u) {v : Address}
    (unchanged : ∀ r ∈ b.changed, ¬ r.Contains v)
    (packet : ¬ b.record.Contains v) (wire : ¬ b.wire.Contains v)
    (stack : ¬ (b.scratch p).Contains v) : u v.toNat = t v.toNat :=
  h.keep v ⟨fun r mem => unchanged r (writerChanges (calls := calls) (layout := layout) (s := q) hx mem),
    packet,fun x => wire ((g.writerWire (calls := calls) (layout := layout)
    (job := job) room).2 _ x),fun x => stack (submem g.writerCounts x),
    fun x => stack (submem (g.writerScratch (calls := calls) (layout := layout) (s := q) (job := job)) x)⟩

theorem Installed.afterWriter (bank : Installed p b m t slots) (g : Geometry p b)
    (room : q.wire.length ≤ b.q.room)
    (hx : StreamSlot job ∈ b.slots) (h : WriterResult p b calls layout q job t u) {d : Nat} {w : Address}
    (saved : (d,w) ∈ slots) (safe : d+8 ≤ writerStart p+40 ∨ writerStart p+48 ≤ d) :
    wordAt u (cell p b d) = w := by
  obtain ⟨hit,pos,_⟩ := bank.aligned _ _ saved
  refine Eq.trans ?_ (bank.value _ _ saved)
  apply sameWord (subvalid g.scratch hit) (includes (Nat.le_refl 8))
  intro v live
  have st := submem (Geometry.scratchStack p b) (submem hit live)
  have dis : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  refine h.keep v ⟨fun _ hr x => dis v (submem (g.childState (calls := calls) (layout := layout) (s := q) hx hr) x) st,
    fun x => g.recordStack _ x st,fun x => g.wireStack _
    ((g.writerWire (calls := calls) (layout := layout) (job := job) room).2 _ x) st,?_,?_⟩
  · intro x
    change (Region.mk (localPtr p b (writerOffset p+40)) 8).Contains v at x
    have loc := g.localFit (off := writerOffset p+40) (by cases p <;> decide)
    unfold writerStart at safe
    simp only [Region.Contains] at live x
    omega
  · intro x
    have endAt := (g.writerStack (calls := calls) (layout := layout) (s := q) (job := job)).2
    have high := submem (StreamOut.Registered.Geometry.scratchStack p
      (writer b calls layout q job)) x
    simp only [Region.Contains,StreamOut.Registered.Buffers.stack] at live high endAt
    omega

end Quic.AppFrames.Registered
