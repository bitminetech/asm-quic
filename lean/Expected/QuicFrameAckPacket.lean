import Expected.QuicFrameAckDelivered
import Expected.QuicFrameAckReadWord
import Requirements.QuicVget

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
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

variable {b : Buffers} {x : Packet} {m t : Bytes}

end Quic.FrameAck.Registered
