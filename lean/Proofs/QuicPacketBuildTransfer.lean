import Proofs.QuicPacketBuildWire

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.StreamFrame.Registered (Placed ByteWrite address_add)
open Quic.StreamRead (address)

structure Transfer where
  src : Address
  pos : Nat
  count : Nat

def Transfer.dst (q : Transfer) (b : Buffers) := b.atByte q.pos
def Transfer.endAt (q : Transfer) (b : Buffers) := b.atByte (q.pos + q.count)
def Transfer.data (q : Transfer) (m : Bytes) :=
  (List.range q.count).map fun j => m (address q.src j).toNat

structure Room (b : Buffers) (q : Transfer) : Prop where
  fit : b.start + q.pos + q.count ≤ 1184
  source : q.count ≠ 0 → inside b.state q.src q.count

variable {p : Profile} {b : Buffers} {q : Transfer} {m t u : Bytes} {i : Nat}

theorem Transfer.length (q : Transfer) (m : Bytes) : (q.data m).length = q.count := by
  simp [Transfer.data]

theorem Room.srcByte (h : Room b q) (g : Geometry p b) (hit : i < q.count) :
    inside b.state (address q.src i) 1 :=
  subinside (h.source (by omega)) (inside_offset (subvalid g.state (h.source (by omega)))
    (d := i) (w := 1) hit (by decide))

theorem Room.dstByte (h : Room b q) (g : Geometry p b) (hit : i < q.count) :
    inside b.wire (address (q.dst b) i) 1 := by
  rw [Transfer.dst,atByte_add]
  exact g.wireByte (by have := h.fit;omega)

theorem Room.srcHit (h : Room b q) (g : Geometry p b) (hit : i < q.count) :
    b.state.Contains (address q.src i) :=
  submem (h.srcByte g hit) ⟨Nat.le_refl _,Nat.lt_succ_self _⟩

theorem Room.dstHit (h : Room b q) (g : Geometry p b) (hit : i < q.count) :
    b.wire.Contains (address (q.dst b) i) :=
  submem (h.dstByte g hit) ⟨Nat.le_refl _,Nat.lt_succ_self _⟩

structure Progress (b : Buffers) (q : Transfer) (m t : Bytes) (i : Nat) : Prop where
  room : Room b q
  le : i ≤ q.count
  placed : Placed m t (q.dst b) ((q.data m).take i)

theorem Progress.start (r : Room b q) (m : Bytes) : Progress b q m m 0 :=
  ⟨r,Nat.zero_le _,Placed.nil _ _⟩

theorem Progress.complete (h : Progress b q m t i) (done : i = q.count) :
    Placed m t (q.dst b) (q.data m) := by
  have := h.placed
  rw [List.take_of_length_le (by rw [q.length,done];omega)] at this
  exact this

theorem Progress.byte (h : Progress b q m t i) (g : Geometry p b) (hit : i < q.count)
    (put : ByteWrite t u (address (q.dst b) i) (t (address q.src i).toNat)) :
    Progress b q m u (i+1) := by
  have fit := h.room.fit
  have len : ((q.data m).take i).length = i := by rw [List.length_take,q.length];omega
  have old := g.outsideWire (n := q.pos) (by rw [len];omega) h.placed _
    (g.stateWire _ (h.room.srcHit g hit))
  have chunk : (q.data m).take (i+1) = (q.data m).take i ++ [t (address q.src i).toNat] := by
    rw [old,List.take_succ_eq_append_getElem (show i < (q.data m).length by rw [q.length];exact hit)]
    simp [Transfer.data]
  refine ⟨h.room,hit,?_⟩
  rw [chunk]
  exact h.placed.append (by rw [len];exact put.single)
    (g.atByteBound (by rw [len,List.length_singleton];omega))

end Quic.PacketBuild.Registered
