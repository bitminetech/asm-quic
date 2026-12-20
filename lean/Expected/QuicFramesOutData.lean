import Expected.QuicFramesOutContract
import Expected.QuicAppFramesData

namespace Quic.FramesOut.Registered

open Quic.Baseline

abbrev Word := Address → BitVec 64
abbrev Byte := Address → BitVec 8

open Quic.AppFrames.Registered (Slot Assigned head Updated)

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
  spaceOffset : (word (b.request + 8)).toNat = b.spaceOffset
  start : (word (b.request + 16)).toNat = b.start
  space : (word (b.packet + 32)).toNat = b.space
  phase : word (b.connection + 8) = b.phase.toBitVec
  error : word (b.connection + 80) = b.error.toBitVec
  clock : (word (b.arena + 208)).toNat = b.now
  hs : word (b.connection + 840) = b.handshakeKeys.toBitVec
  app : word (b.connection + 1336) = b.appKeys.toBitVec
  keys : word b.sprec = b.gate.spaceFlags.toBitVec
  received : (word (b.sprec + 32)).toNat = b.received
  ackCount : word (b.sprec + 40) = b.ackCount.toBitVec
  ackAt : word (b.sprec + 48) = b.ackAt.toBitVec
  nranges : (word (b.sprec + 72)).toNat = b.ranges.length
  ranges : ∀ i r, b.ranges[i]? = some r →
    (word (StreamRead.address b.sprec (80 + 16*i))).toNat = r.low.val ∧
    (word (StreamRead.address b.sprec (88 + 16*i))).toNat = r.high.val
  crypto : (word (b.sprec + 368)).toNat = b.cryptoOffset
  cryptoSize : (word (b.sprec + 376)).toNat = b.cryptoSize
  cryptoSent : word (b.sprec + 384) = b.cryptoSent.toBitVec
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

def request (b : Buffers) (word : Word) (byte : Byte) : Request :=
  ⟨b.start,b.space,b.phase,b.now,b.received,b.ranges,b.handshakeKeys,b.appKeys,b.error,
    StreamRead.snapshot byte b.source b.cryptoSize,
    {b.q with challenge := UInt64.ofBitVec (word (b.connection + 2376))},
    b.slots.map (AppFrames.Registered.entry (view b word byte)),b.errorBound,
    by simpa [StreamRead.snapshot] using b.cryptoBound⟩

def initial (b : Buffers) (byte : Byte) : State :=
  ⟨AppFrames.initial b.flags b.pending b.sent b.gate (packetAt b byte),b.ackCount,b.ackAt,b.cryptoSent⟩

def outcome (b : Buffers) (word : Word) (byte : Byte) :=
  reference (request b word byte) (initial b byte)

def stable (b : Buffers) (i : Nat) :=
  ∀ r ∈ b.changed, ¬ r.Contains (StreamRead.address b.arena i)

structure Loans (b : Buffers) (word : Word)
    (publicHeader payloadLoan : Nat → Prop) : Prop where
  reader : ∀ q f ls, Slot.assigned q f ls ∈ b.slots →
    ∀ k : StreamRead.Public, k.queue = q.queue → k.arena = b.arena →
      k.values.arenaExtent = b.q.arena → StreamRead.Provenance k word publicHeader payloadLoan
  headers : ∀ link, publicHeader link → ∀ i < 16, stable b (link+i)
  payload : ∀ i, payloadLoan i → stable b i
  crypto : ∀ i < b.cryptoSize, stable b (b.cryptoOffset+i)
  privateCrypto : ∀ link, publicHeader link → ∀ i < 16, ∀ j < b.cryptoSize,
    link+i ≠ b.cryptoOffset+j

structure Delivery (b : Buffers) (prior : Byte) (result : State)
    (status : Address) (word : Word) (byte : Byte) : Prop where
  returned : status = 0
  spaceFlags : word b.sprec = result.app.gate.spaceFlags.toBitVec
  ackCount : word (b.sprec + 40) = result.ackCount.toBitVec
  ackAt : word (b.sprec + 48) = result.ackAt.toBitVec
  cryptoSent : word (b.sprec + 384) = result.sent.toBitVec
  flags : word (b.connection + 72) = result.app.flags.toBitVec
  retire : word (b.connection + 224) = (result.app.retirement b.q).toBitVec
  charged : (word (b.connection + 2120)).toNat = result.app.connSent
  streams : ∀ i u, result.app.changed i = some u → Updated (b.stream i) word u
  packet : ∀ i < 160, packetAt b byte i = result.app.packet i
  report : (word b.report).toNat = result.app.wire.length
  output : StreamRead.snapshot byte b.cursor result.app.wire.length = result.app.wire
  leading : ∀ i < b.start, byte (StreamRead.address b.output i) = prior (StreamRead.address b.output i)

end Quic.FramesOut.Registered
