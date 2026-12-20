import Proofs.QuicStreamOutWriterGeometry
import Proofs.QuicStreamOutRetries

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid submem)

def DataKeep (p : Profile) (b : Buffers) (orig m : Bytes) :=
  ∀ v : Address, untouched p b v → m v.toNat = orig v.toNat

structure DataView (p : Profile) (b : Buffers) (orig m : Bytes) (s : State) : Prop where
  within : Within b.q s
  keep : DataKeep p b orig m
  base : GateValues b orig (gateBaseValues b s)
  flags : wordAt m (b.stream+48) = s.flags.toBitVec
  sent : (wordAt m (b.stream+104)).toNat = s.sent
  charged : (wordAt m (b.connection+2120)).toNat = s.connSent
  losses : LossImage b (wordAt m) s.losses
  packetFlags : wordAt m (b.packet+40) = s.gate.packetFlags.toBitVec
  used : wordAt m (b.packet+48) = s.gate.referenceCount.toBitVec
  packet : PacketView b m s.packet
  wire : WireView b m s.wire
  leading : Leading b orig m

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {s : State} {d : Nat} {v : Address}

theorem DataKeep.read (h : DataKeep p b orig m) (g : Geometry p b)
    (span : HeapFree.Registered.inside b.state v 8)
    (away : ∀ r ∈ b.changed, (Region.mk v 8).Disjoint r) :
    wordAt m v = wordAt orig v := by
  apply sameWord (subvalid g.state span) (includes (Nat.le_refl 8))
  intro a live
  have hit := submem span live
  exact h a ⟨fun _ mem => away _ mem _ live,fun pkt => g.recordState a pkt hit,
    g.stateWire a hit,(List.pairwise_cons.mp g.apart).1 _ (by simp) _ hit,
    fun x => (List.pairwise_cons.mp g.apart).1 _ (by simp) _ hit
      (submem (Geometry.scratchStack _ _) x)⟩

private theorem mutablePositions (g : Geometry p b) :
    (b.stream+48).toNat = b.stream.toNat+48 ∧
    (b.stream+104).toNat = b.stream.toNat+104 ∧
    (b.stream+128).toNat = b.stream.toNat+128 ∧
    (b.stream+136).toNat = b.stream.toNat+136 ∧
    (b.connection+2120).toNat = b.connection.toNat+2120 := by
  have stream (i : Nat) (fit : i+8 ≤ 352) :
      (b.stream+BitVec.ofNat 64 i).toNat = b.stream.toNat+i :=
    offset_nat g.slot fit (by decide)
  exact ⟨stream 48 (by decide),stream 104 (by decide),stream 128 (by decide),stream 136 (by decide),
    offset_nat (subvalid g.state g.connRange) (d := 2120) (w := 8) (by change 2120 + 8 ≤ 2240;decide) (by decide)⟩

theorem DataKeep.stream (h : DataKeep p b orig m) (g : Geometry p b)
    (safe : d+8 ≤ 48 ∨ (56 ≤ d ∧ d+8 ≤ 104) ∨ (112 ≤ d ∧ d+8 ≤ 128)) :
    wordAt m (b.stream+BitVec.ofNat 64 d) = wordAt orig (b.stream+BitVec.ofNat 64 d) := by
  have fit : d+8 ≤ 352 := by omega
  refine h.read g (g.streamRead fit) ?_
  have loc : (b.stream+BitVec.ofNat 64 d).toNat = b.stream.toNat+d :=
    offset_nat g.slot fit (by decide)
  obtain ⟨a,c,e,f,i⟩ := mutablePositions g
  have := g.position
  have := g.conn
  have := g.connection_nat
  have := g.streamNat
  intro r mem v hit other
  simp only [Buffers.changed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp only [Region.Contains] at hit other <;> omega

theorem DataKeep.conn (h : DataKeep p b orig m) (g : Geometry p b)
    (fit : d+8 ≤ 2240) (safe : d+8 ≤ 2120 ∨ 2128 ≤ d) :
    wordAt m (b.connection+BitVec.ofNat 64 d) = wordAt orig (b.connection+BitVec.ofNat 64 d) := by
  refine h.read g (g.connectionRead fit) ?_
  have loc : (b.connection+BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connRange) fit (by decide)
  obtain ⟨a,c,e,f,i⟩ := mutablePositions g
  have := g.position
  have := g.conn
  have := g.connection_nat
  have := g.streamNat
  intro r mem v hit other
  simp only [Buffers.changed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp only [Region.Contains] at hit other <;> omega

theorem DataKeep.size (h : DataKeep p b orig m) (g : Geometry p b) :
    wordAt m b.arena = wordAt orig b.arena := by
  have := g.position
  have := g.conn
  have := g.connStart
  have := g.streamEnd
  have := g.connection_nat
  have := g.streamNat
  refine h.read g (includes (by change 8 ≤ b.q.arena;omega)) ?_
  obtain ⟨a,c,e,f,i⟩ := mutablePositions g
  intro r mem v hit other
  simp only [Buffers.changed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp only [Region.Contains] at hit other <;> omega

theorem DataView.gate (h : DataView p b orig m s) (g : Geometry p b) : GateValues b m s.gate :=
  ⟨h.packetFlags,h.used,
    (h.keep.conn g (d := 2216) (by decide) (by decide)).trans h.base.count,
    (h.keep.conn g (d := 2200) (by decide) (by decide)).trans h.base.capacity,
    (h.keep.conn g (d := 2224) (by decide) (by decide)).trans h.base.flight,
    (h.keep.conn g (d := 2232) (by decide) (by decide)).trans h.base.window,
    (sameWord g.args (g.requestRead (d := 16) (by decide)) (fun v hit =>
      h.keep v (g.protectedRead (by simp [Buffers.inputs]) hit))).trans h.base.space,
    h.base.constant⟩

end Quic.StreamOut.Registered
