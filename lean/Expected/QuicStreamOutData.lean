import Expected.QuicStreamOutContract
import Expected.QuicStreamReadContract

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev Word := Address → BitVec 64
abbrev Byte := Address → BitVec 8

def rangeAt (b : Buffers) (i : Nat) := StreamRead.address b.stream (136+16*i)

/-- The count shares its word with other metadata. All four slots, including
    unused ones, have a defined post-state. -/
structure LossImage (b : Buffers) (word : Word) (ls : Losses) : Prop where
  count : ((word (b.stream + 128)).setWidth 8).toNat = ls.count
  first : ∀ i < 4, (word (rangeAt b i)).toNat = (ls.slot i).first
  stop : ∀ i < 4, (word (rangeAt b i + 8)).toNat = (ls.slot i).stop

structure Inputs (b : Buffers) (word : Word) : Prop where
  size : (word b.arena).toNat = b.q.arena
  table : (word (b.arena + 928)).toNat = b.table
  generation : (word b.stream).setWidth 32 = b.q.generation.toBitVec
  id : word (b.stream + 32) = b.q.id.toBitVec
  streamFlags : word (b.stream + 48) = b.flags.toBitVec
  code : word (b.stream + 64) = b.q.appCode.toBitVec
  head : (word (b.stream + 72)).toNat = b.q.queue.head
  base : (word (b.stream + 88)).toNat = b.q.queue.base
  written : (word (b.stream + 96)).toNat = b.q.queue.written
  sent : word (b.stream + 104) = b.q.sent.toBitVec
  tx : (word (b.stream + 120)).toNat = b.q.txMax
  lost : LossImage b word b.losses
  rx : word (b.stream + 336) = b.q.rxMax.toBitVec
  offset : (word b.request).toNat = b.streamOffset
  conn : (word (b.request + 8)).toNat = b.connOffset
  space : word (b.request + 16) = b.gate.spaceFlags.toBitVec
  room : (word (b.request + 24)).toNat = b.q.room
  skip : (word (b.request + 32)).toNat = b.q.skip
  flags : word (b.packet + 40) = b.gate.packetFlags.toBitVec
  used : word (b.packet + 48) = b.gate.referenceCount.toBitVec
  limit : (word (b.connection + 2112)).toNat = b.q.connMax
  charged : (word (b.connection + 2120)).toNat = b.q.connSent
  count : word (b.connection + 2216) = b.gate.sentCount.toBitVec
  capacity : word (b.connection + 2200) = b.gate.sentCapacity.toBitVec
  flight : word (b.connection + 2224) = b.gate.inFlight.toBitVec
  window : word (b.connection + 2232) = b.gate.congestionWindow.toBitVec

def packetAt (b : Buffers) (byte : Byte) (i : Nat) := byte (StreamRead.address b.packet i)

def view (b : Buffers) (word : Word) (byte : Byte) : QueueView :=
  ⟨StreamRead.metadata word b.arena,fun i => UInt8.ofBitVec (byte (StreamRead.address b.arena i))⟩

def outcome (b : Buffers) (word : Word) (byte : Byte) :=
  reference b.q (view b word byte) b.flags b.losses b.gate (packetAt b byte)

def stable (b : Buffers) (i : Nat) :=
  ∀ r ∈ b.changed, ¬ r.Contains (StreamRead.address b.arena i)

/-- Every reachable header is public, every reachable payload byte belongs
    to the stream, and neither overlaps the scheduler's mutable fields. -/
structure Loans (b : Buffers) (word : Word)
    (publicHeader payloadLoan : Nat → Prop) : Prop where
  reader : ∀ k : StreamRead.Public, k.queue = b.q.queue → k.arena = b.arena →
    k.values.arenaExtent = b.q.arena → StreamRead.Provenance k word publicHeader payloadLoan
  headers : ∀ link, publicHeader link → ∀ i < 16, stable b (link+i)
  payload : ∀ i, payloadLoan i → stable b i

structure Delivery (b : Buffers) (prior : Byte) (result : State)
    (status : Address) (word : Word) (byte : Byte) : Prop where
  returned : status = 0
  flags : word (b.stream + 48) = result.flags.toBitVec
  sent : (word (b.stream + 104)).toNat = result.sent
  charged : (word (b.connection + 2120)).toNat = result.connSent
  losses : LossImage b word result.losses
  packet : ∀ i < 160, packetAt b byte i = result.packet i
  report : (word b.report).toNat = result.wire.length
  output : StreamRead.snapshot byte b.cursor result.wire.length = result.wire
  leading : ∀ i < b.q.skip, byte (StreamRead.address b.output i) = prior (StreamRead.address b.output i)

end Quic.StreamOut.Registered
