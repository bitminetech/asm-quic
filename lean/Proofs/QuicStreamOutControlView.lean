import Proofs.QuicStreamOutPublish

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamFrame.Registered (Placed)

def ControlKeep (b : Buffers) (orig m : Bytes) :=
  ∀ v : Address, ¬ (Region.mk (b.stream+48) 8).Contains v →
    ¬ b.record.Contains v → ¬ b.wire.Contains v → m v.toNat = orig v.toNat

def WireView (b : Buffers) (m : Bytes) (xs : List UInt8) :=
  ∀ i (hi : i < xs.length), m (b.atByte i).toNat = xs[i]

def gateBaseValues (b : Buffers) (s : State) :=
  {s.gate with packetFlags := b.gate.packetFlags, referenceCount := b.gate.referenceCount}

def Leading (b : Buffers) (orig m : Bytes) :=
  ∀ i < b.q.skip, m (StreamRead.address b.output i).toNat = orig (StreamRead.address b.output i).toNat

structure ControlView (b : Buffers) (orig m : Bytes) (s : State) : Prop where
  room : s.wire.length ≤ b.q.room
  keep : ControlKeep b orig m
  fields : ControlData b orig
  generation : (wordAt orig b.stream).setWidth 32 = b.q.generation.toBitVec
  base : GateValues b orig (gateBaseValues b s)
  flags : wordAt m (b.stream+48) = s.flags.toBitVec
  packetFlags : wordAt m (b.packet+40) = s.gate.packetFlags.toBitVec
  used : wordAt m (b.packet+48) = s.gate.referenceCount.toBitVec
  packet : PacketView b m s.packet
  wire : WireView b m s.wire
  leading : Leading b orig m

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {s : State} {c : Control}

theorem Geometry.leading (g : Geometry p b) {i : Nat} (hi : i < b.q.skip) :
    b.wire.Contains (StreamRead.address b.output i) :=
  Quic.HeapAlloc.Registered.offset_in g.wire (includes (Nat.le_refl (b.q.skip+b.q.room)))
    (by omega : i < b.q.skip+b.q.room)

theorem Geometry.stateWire (g : Geometry p b) : b.state.Disjoint b.wire :=
  (List.pairwise_cons.mp g.apart).1 _ (by simp)

theorem Geometry.recordWire (g : Geometry p b) : b.record.Disjoint b.wire :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem ControlKeep.protected (keep : ControlKeep b orig m) (p : Profile)
    (v : Address) (ok : untouched p b v) : m v.toNat = orig v.toNat :=
  keep v (ok.1 _ List.mem_cons_self) ok.2.1 ok.2.2.1

theorem ControlKeep.state (keep : ControlKeep b orig m) (g : Geometry p b) (v : Address)
    (hit : b.state.Contains v) (miss : ¬ (Region.mk (b.stream+48) 8).Contains v) :
    m v.toNat = orig v.toNat :=
  keep v miss (fun r => g.recordState v r hit) (g.stateWire v hit)

theorem ControlKeep.stream (keep : ControlKeep b orig m) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 352) (away : d+8 ≤ 48 ∨ 56 ≤ d) :
    wordAt m (b.stream+BitVec.ofNat 64 d) = wordAt orig (b.stream+BitVec.ofNat 64 d) := by
  have valid := subvalid g.state (g.streamRead fit)
  apply sameWord valid (includes (Nat.le_refl 8))
  intro v hv
  refine keep.state g v (submem (g.streamRead fit) hv) ?_
  have loc : (b.stream+BitVec.ofNat 64 d).toNat = b.stream.toNat+d :=
    offset_nat g.slot fit (by decide)
  have flag : (b.stream+48).toNat = b.stream.toNat+48 :=
    offset_nat g.slot (d := 48) (w := 8) (by change 48+8 ≤ 352;decide) (by decide)
  simp only [Region.Contains,loc,flag] at hv ⊢
  omega

theorem ControlKeep.conn (keep : ControlKeep b orig m) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 2240) :
    wordAt m (b.connection+BitVec.ofNat 64 d) = wordAt orig (b.connection+BitVec.ofNat 64 d) := by
  apply sameWord (subvalid g.state g.connRange)
    (Quic.HeapAlloc.Registered.inside_offset (subvalid g.state g.connRange) fit (by decide))
  intro v hv
  refine keep.state g v (submem g.connRange hv) ?_
  have flag : (b.stream+48).toNat = b.stream.toNat+48 :=
    offset_nat g.slot (d := 48) (w := 8) (by change 48+8 ≤ 352;decide) (by decide)
  have := g.conn
  have := g.position
  have := g.streamNat
  have := g.connection_nat
  simp only [Region.Contains,flag] at hv ⊢
  omega

def startState (b : Buffers) (orig : Bytes) :=
  initial b.q b.flags b.losses b.gate (packetAt b (byteView orig))

theorem ControlView.start (g : Geometry p b) {word : Word} (fields : Inputs b word)
    (original : Views word orig) : ControlView b orig orig (startState b orig) := by
  have gate := GateValues.start g fields original
  refine ⟨Nat.zero_le _,fun _ _ _ _ => rfl,ControlData.start g fields original,?_,gate,?_,
    gate.flags,gate.used,fun _ _ => rfl,?_,fun _ _ => rfl⟩
  · rw [← original _ (subvalid g.slot (includes (by decide : 8 ≤ 352)))]
    exact fields.generation
  · rw [← original _ (subvalid g.state g.flagRange.1)]
    exact fields.streamFlags
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim

theorem ControlView.data (h : ControlView b orig m s) (g : Geometry p b) : ControlData b m := by
  intro j
  exact (h.keep.stream g (d := j.source) (by cases j <;> decide) (by cases j <;> decide)).trans
    (h.fields j)

theorem ControlView.gate (h : ControlView b orig m s) (g : Geometry p b) :
    GateValues b m s.gate := by
  have conn := fun d fit => h.keep.conn g (d := d) fit
  exact ⟨h.packetFlags,h.used,(conn 2216 (by decide)).trans h.base.count,
    (conn 2200 (by decide)).trans h.base.capacity,(conn 2224 (by decide)).trans h.base.flight,
    (conn 2232 (by decide)).trans h.base.window,
    (sameWord g.args (g.requestRead (d := 16) (by decide)) (fun v hit =>
      h.keep.protected p v (g.protectedRead (by simp [Buffers.inputs]) hit))).trans h.base.space,
    h.base.constant⟩

theorem ControlView.recordData (h : ControlView b orig m s) (g : Geometry p b)
    (allowed : MayElicit.allowed {s.gate with needsReference := 1} = true) :
    RecordData b m s.gate.referenceCount := by
  refine ⟨h.used,?_,?_⟩
  · have same := h.keep.stream g (d := 0) (by decide) (by decide)
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at same
    rw [same];exact h.generation
  · simp [MayElicit.allowed] at allowed
    exact allowed.1.2

end Quic.StreamOut.Registered
