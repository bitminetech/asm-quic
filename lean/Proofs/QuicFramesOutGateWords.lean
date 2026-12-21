import Proofs.QuicFramesOutGateInput
import Proofs.QuicFramesOutAckReply

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.AppFrames.Registered (Slot)

variable {p : Profile} {b : Buffers} {orig m : Bytes} {q : State}
    {d : Nat} {word : Word}

theorem Geometry.connClean (g : Geometry p b) (fit : d+8 ≤ 2520)
    (sep : ∀ x : Field, x.index b + 8 ≤ d ∨ d+8 ≤ x.index b)
    {v : Address} (hit : (Region.mk (b.connection + BitVec.ofNat 64 d) 8).Contains v) :
    untouched p b v := by
  have cv := subvalid g.state g.connRange
  have owner := submem (subinside g.connRange (inside_offset cv fit (by decide))) hit
  have apart := (List.pairwise_cons.mp g.apart).1
  refine ⟨?_,apart _ (by simp) v owner,apart _ (by simp) v owner,apart _ (by simp) v owner,
    fun live => apart _ (by simp) v owner (submem (Geometry.scratchStack p b) live)⟩
  have miss (x : Field) : ¬ (Region.mk (x.loc b) 8).Contains v := by
    have := sep x
    simp only [Region.Contains,Field.nat g,offset_nat cv fit (by decide)] at hit ⊢
    omega
  intro r mem
  simp only [Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨x,hx,field⟩
  · exact miss .flags
  · exact miss .retire
  · exact miss .charged
  · exact miss .keys
  · exact miss .count
  · exact miss .deadline
  · exact miss .crypto
  · have endSlot := g.streamEnd hx
    have base := g.streamNat hx
    have valid := g.state
    have := g.conn
    simp only [Region.Valid,Buffers.state] at valid
    simp only [Region.Contains,offset_nat cv fit (by decide),g.connection_nat] at hit
    cases x with
    | unassigned => contradiction
    | assigned z f ls =>
      simp only [Slot.index,Buffers.fields,List.mem_cons,List.not_mem_nil,or_false,
        Buffers.streamOffset] at field base endSlot
      rcases field with rfl|rfl|rfl|rfl <;>
        simp [Region.Contains,BitVec.toNat_add] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem DataView.fixed (h : DataView p b orig m q) (g : Geometry p b) (view : Views word orig)
    (fit : d+8 ≤ 2520) (sep : ∀ x : Field, x.index b + 8 ≤ d ∨ d+8 ≤ x.index b) :
    wordAt m (b.connection + BitVec.ofNat 64 d) = word (b.connection + BitVec.ofNat 64 d) := by
  have cv := subvalid g.state g.connRange
  have valid := subvalid cv (inside_offset cv fit (by decide))
  rw [view _ valid]
  exact sameWord valid (includes (Nat.le_refl 8)) (fun v hit => h.keep v (g.connClean fit sep hit))

structure FixedGate (b : Buffers) (v : MayElicit.Input) : Prop where
  count : v.sentCount = b.gate.sentCount
  capacity : v.sentCapacity = b.gate.sentCapacity
  flight : v.inFlight = b.gate.inFlight
  window : v.congestionWindow = b.gate.congestionWindow

theorem FixedGate.after (b : Buffers) (m : Bytes) : FixedGate b (afterAck b m).app.gate := by
  unfold afterAck ack
  dsimp only
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem FixedGate.cryptoStep (h : FixedGate b q.app.gate) (r : Request) :
    FixedGate b (crypto r q).app.gate := by
  unfold crypto
  split
  · exact ⟨h.count,h.capacity,h.flight,h.window⟩
  · exact h

theorem DataView.gateValues (h : DataView p b orig m q) (g : Geometry p b)
    (fields : Inputs b word) (view : Views word orig) (eq : FixedGate b q.app.gate) :
    GateValues b m q.app.gate := by
  have stable (i : Nat) (lo : 2128 ≤ i) (hi : i+8 ≤ 2520) :
      wordAt m (b.connection + BitVec.ofNat 64 i) = word (b.connection + BitVec.ofNat 64 i) := by
    apply h.fixed g view hi
    intro x
    have := g.space
    cases x <;> simp only [Field.index] <;> omega
  refine ⟨h.packetFlags,h.used,?_,?_,?_,?_,h.spaceFlags⟩
  · rw [eq.count];exact (stable 2216 (by decide) (by decide)).trans fields.count
  · rw [eq.capacity];exact (stable 2200 (by decide) (by decide)).trans fields.capacity
  · rw [eq.flight];exact (stable 2224 (by decide) (by decide)).trans fields.flight
  · rw [eq.window];exact (stable 2232 (by decide) (by decide)).trans fields.window

end Quic.FramesOut.Registered
