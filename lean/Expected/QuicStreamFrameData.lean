import Expected.QuicStreamFrameReader

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev Word := Address → BitVec 64
abbrev Byte := Address → BitVec 8

/-- The public request, stream, connection and packet fields decoded
    from the initial machine. No pre-call output or private stack bytes
    are used to determine any of these values. -/
structure Inputs (b : Buffers) (word : Word) : Prop where
  size : (word b.arena).toNat = b.q.arena
  generation : (word b.stream).setWidth 32 = b.q.generation.toBitVec
  id : word (b.stream + 32) = b.q.id.toBitVec
  head : (word (b.stream + 72)).toNat = b.q.queue.head
  base : (word (b.stream + 88)).toNat = b.q.queue.base
  written : (word (b.stream + 96)).toNat = b.q.queue.written
  offset : word b.request = b.q.offset.toBitVec
  fin : word (b.request + 8) = if b.q.fin then 1 else 0
  count : (word (b.request + 16)).toNat = b.q.count
  slot : word (b.request + 24) = b.q.slot.toBitVec.setWidth 64
  conn : (word (b.request + 32)).toNat = b.connOffset
  space : word (b.request + 40) = b.q.gate.spaceFlags.toBitVec
  room : (word (b.request + 48)).toNat = b.q.room
  start : (word (b.request + 56)).toNat = b.q.start
  flags : word (b.packet + 40) = b.q.gate.packetFlags.toBitVec
  used : word (b.packet + 48) = b.q.gate.referenceCount.toBitVec
  sent : word (b.connection + 2216) = b.q.gate.sentCount.toBitVec
  capacity : word (b.connection + 2200) = b.q.gate.sentCapacity.toBitVec
  flight : word (b.connection + 2224) = b.q.gate.inFlight.toBitVec
  window : word (b.connection + 2232) = b.q.gate.congestionWindow.toBitVec

def outcome (b : Buffers) (word : Word) (byte : Byte) :=
  reference b.q (StreamRead.metadata word b.arena)
    (fun i => UInt8.ofBitVec (byte (StreamRead.address b.arena i)))

def reachesReader (q : Request) (h : representable q) : Prop :=
  admitted q = true ∧ (q.count ≠ 0 ∨ q.fin = true) ∧
  overhead q h ≤ q.room ∧ (0 < q.count → overhead q h < q.room)

def Loans (p : Profile) (b : Buffers) (word : Word)
    (publicHeader payloadLoan : Nat → Prop) : Prop :=
  ∀ h : representable b.q, reachesReader b.q h →
    StreamRead.Provenance (readerKey p b h) word publicHeader payloadLoan

def packetAt (b : Buffers) (byte : Byte) (i : Nat) := byte (StreamRead.address b.packet i)

/-- Success publishes exactly the reported prefix beginning at the cursor.
    A failed queue validation can leave bytes inside the provisional room. -/
structure Delivery (b : Buffers) (prior : Byte) (result : Result)
    (status : Address) (word : Word) (byte : Byte) : Prop where
  returned : status = BitVec.ofNat 64 result.status
  packet : ∀ i < 160, packetAt b byte i = result.packet b.q (packetAt b prior) i
  report : result.status = 0 → word b.report = BitVec.ofNat 64 result.report.1 ∧
    word (b.report + 8) = BitVec.ofNat 64 result.report.2
  output : ∀ plan wire, result = .sent plan wire → StreamRead.snapshot byte b.cursor wire.length = wire
  preserved : ∀ i < b.wire.size, (i < b.q.start ∨
      (result.status = 0 ∧ b.q.start + result.report.2 ≤ i)) →
    byte (StreamRead.address b.output i) = prior (StreamRead.address b.output i)

end Quic.StreamFrame.Registered
