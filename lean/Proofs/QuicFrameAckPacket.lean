import Proofs.QuicFrameAckState
import Proofs.QuicFrameAckDelivered
import Requirements.QuicVget

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

def byte (m : Bytes) (v : Address) := (m v.toNat).toBitVec

def bytesAt (b : Buffers) (m : Bytes) (start : Nat) :=
  Vget.wireBytes (BitVec.ofNat 64 (b.stop - start)) (byte m)
    (b.packet + BitVec.ofNat 64 start)

structure Packet where
  q : Input
  nextPN : Address
  exponent : Address
  wire : Wire
  deriving DecidableEq

namespace Packet
variable (x : Packet) (b : Buffers) (m : Bytes)

def first := x.q.first.toNat
def ecn := x.q.kind == 3
def result := reference x.wire x.q.space.toNat x.ecn x.nextPN.toNat x.exponent.toNat
def nextAddress := b.connection + BitVec.ofNat 64 (352 + 496*x.q.space.toNat)

structure Valid : Prop where
  args : Arguments b m x.q
  space : x.q.space.toNat < 3
  kind : x.q.kind = 2 ∨ x.q.kind = 3
  ordered : x.first ≤ b.stop
  size : b.stop - x.first ≤ 1504
  bytes : bytesAt b m x.first = x.wire
  next : wordAt m (x.nextAddress b) = x.nextPN
  scale : wordAt m (b.connection+2088) = x.exponent
  negotiated : x.exponent.toNat ≤ 20
  scratch : wordAt m b.work = 12336

end Packet

variable {p : Profile} {b : Buffers} {x : Packet} {m t : Bytes} {i : Nat}

theorem bytesAt_length (g : Geometry p b) : (bytesAt b m i).length = b.stop-i := by
  have := g.bounded
  simp only [bytesAt,Vget.wireBytes,List.length_map,List.length_range,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b.stop - i < 2^64 by omega)]

theorem bytesAt_suffix (g : Geometry p b) (m : Bytes) (i n : Nat) :
    (bytesAt b m i).drop n = bytesAt b m (i+n) := by
  apply List.ext_getElem
  · rw [List.length_drop,bytesAt_length g,bytesAt_length g,Nat.sub_sub]
  · intro j h h'
    rw [List.getElem_drop]
    unfold bytesAt Vget.wireBytes
    simp only [List.getElem_map,List.getElem_range,Vget.relativeAddress,
      BitVec.ofNat_add,BitVec.add_assoc]

theorem bytesAt_equal (g : Geometry p b)
    (agree : ∀ v, b.input.Contains v → m v.toNat = t v.toNat) (i : Nat) :
    bytesAt b m i = bytesAt b t i := by
  unfold bytesAt Vget.wireBytes
  apply List.map_congr_left
  intro j hj
  have := g.bounded
  rw [List.mem_range,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hj
  have hit := offset_in g.input (inside_offset g.input (d := i) (w := b.stop-i)
    (by change i + _ ≤ b.stop; omega) (by omega)) hj
  simp only [Vget.relativeAddress,byte]
  exact congrArg (fun z : UInt8 => UInt8.ofBitVec z.toBitVec) (agree _ hit)

theorem Packet.Valid.length (h : x.Valid b m) (g : Geometry p b) :
    x.wire.length = b.stop-x.first := by
  rw [← h.bytes,bytesAt_length g]

theorem Packet.Valid.bounds (h : x.Valid b m) (g : Geometry p b) :
    Bounded x.wire.length x.nextPN.toNat x.q.space.toNat x.result :=
  reference_bounded (show x.wire.length ≤ 1504 by rw [h.length g]; exact h.size) _ _ _ _

end Quic.FrameAck.Registered
