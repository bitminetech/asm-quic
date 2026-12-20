import Expected.QuicAppFramesContract
import Expected.QuicStreamReadContract

namespace Quic.AppFrames.Registered

open Quic.Baseline

abbrev Word := Address → BitVec 64
abbrev Byte := Address → BitVec 8

def rangeAt (a : Address) (i : Nat) := StreamRead.address a (136+16*i)

structure LossImage (a : Address) (word : Word) (ls : StreamOut.Losses) : Prop where
  count : ((word (a + 128)).setWidth 8).toNat = ls.count
  first : ∀ i < 4, (word (rangeAt a i)).toNat = (ls.slot i).first
  stop : ∀ i < 4, (word (rangeAt a i + 8)).toNat = (ls.slot i).stop

structure Assigned (a : Address) (word : Word) (q : StreamOut.Source) (flags : UInt64)
    (ls : StreamOut.Losses) : Prop where
  generation : (word a).setWidth 32 = q.generation.toBitVec
  id : word (a + 32) = q.id.toBitVec
  streamFlags : word (a + 48) = flags.toBitVec
  code : word (a + 64) = q.appCode.toBitVec
  head : (word (a + 72)).toNat = q.queue.head
  base : (word (a + 88)).toNat = q.queue.base
  written : (word (a + 96)).toNat = q.queue.written
  sent : word (a + 104) = q.sent.toBitVec
  tx : (word (a + 120)).toNat = q.txMax
  lost : LossImage a word ls
  rx : word (a + 336) = q.rxMax.toBitVec

def Chain (b : Buffers) (word : Word) : List Slot → Prop
  | [] => True
  | x :: xs =>
    word (b.stream x.index + 24) = head xs ∧
    (match x with
     | .unassigned i => word (b.stream i + 32) = 0xffffffffffffffff
     | .assigned q f ls => Assigned (b.stream q.slot) word q f ls) ∧
    Chain b word xs

structure Inputs (b : Buffers) (word : Word) : Prop where
  size : (word b.arena).toNat = b.q.arena
  table : (word (b.arena + 928)).toNat = b.table
  conn : (word b.request).toNat = b.connOffset
  space : word (b.request + 8) = b.gate.spaceFlags.toBitVec
  room : (word (b.request + 16)).toNat = b.q.room
  skip : (word (b.request + 24)).toNat = b.q.skip
  flags : word (b.packet + 40) = b.gate.packetFlags.toBitVec
  used : word (b.packet + 48) = b.gate.referenceCount.toBitVec
  controls : word (b.connection + 72) = b.flags.toBitVec
  retire : word (b.connection + 224) = if b.pending then b.q.sequence.toBitVec else 0xffffffffffffffff
  limit : (word (b.connection + 2112)).toNat = b.q.connMax
  charged : (word (b.connection + 2120)).toNat = b.sent
  rx : word (b.connection + 2128) = b.q.rxMax.toBitVec
  peer : word (b.connection + 2168) = b.q.peerMax.toBitVec
  first : word (b.connection + 2184) = head b.slots
  count : word (b.connection + 2216) = b.gate.sentCount.toBitVec
  capacity : word (b.connection + 2200) = b.gate.sentCapacity.toBitVec
  flight : word (b.connection + 2224) = b.gate.inFlight.toBitVec
  window : word (b.connection + 2232) = b.gate.congestionWindow.toBitVec
  chain : Chain b word b.slots

def packetAt (b : Buffers) (byte : Byte) (i : Nat) := byte (StreamRead.address b.packet i)

def view (b : Buffers) (word : Word) (byte : Byte) : StreamOut.QueueView :=
  ⟨StreamRead.metadata word b.arena,fun i => UInt8.ofBitVec (byte (StreamRead.address b.arena i))⟩

def entry (v : StreamOut.QueueView) : Slot → Entry
  | .unassigned i => .unassigned i
  | .assigned q f ls => .assigned ⟨q,v,f,ls⟩

def request (b : Buffers) (word : Word) :=
  {b.q with challenge := UInt64.ofBitVec (word (b.connection + 2376))}

def outcome (b : Buffers) (word : Word) (byte : Byte) :=
  reference (request b word) (b.slots.map (entry (view b word byte)))
    b.flags b.pending b.sent b.gate (packetAt b byte)

def stable (b : Buffers) (i : Nat) :=
  ∀ r ∈ b.changed, ¬ r.Contains (StreamRead.address b.arena i)

structure Loans (b : Buffers) (word : Word)
    (publicHeader payloadLoan : Nat → Prop) : Prop where
  reader : ∀ q f ls, Slot.assigned q f ls ∈ b.slots →
    ∀ k : StreamRead.Public, k.queue = q.queue → k.arena = b.arena →
      k.values.arenaExtent = b.q.arena → StreamRead.Provenance k word publicHeader payloadLoan
  headers : ∀ link, publicHeader link → ∀ i < 16, stable b (link+i)
  payload : ∀ i, payloadLoan i → stable b i

structure Updated (a : Address) (word : Word) (u : Update) : Prop where
  flags : word (a + 48) = u.flags.toBitVec
  sent : (word (a + 104)).toNat = u.sent
  losses : LossImage a word u.losses

structure Delivery (b : Buffers) (prior : Byte) (result : State)
    (status : Address) (word : Word) (byte : Byte) : Prop where
  returned : status = 0
  flags : word (b.connection + 72) = result.flags.toBitVec
  retire : word (b.connection + 224) = (result.retirement b.q).toBitVec
  charged : (word (b.connection + 2120)).toNat = result.connSent
  streams : ∀ i u, result.changed i = some u → Updated (b.stream i) word u
  packet : ∀ i < 160, packetAt b byte i = result.packet i
  report : (word b.report).toNat = result.wire.length
  output : StreamRead.snapshot byte b.cursor result.wire.length = result.wire
  leading : ∀ i < b.q.skip, byte (StreamRead.address b.output i) = prior (StreamRead.address b.output i)

end Quic.AppFrames.Registered
