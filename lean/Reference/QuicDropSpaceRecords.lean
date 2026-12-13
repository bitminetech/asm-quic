import EthLib.Base.ByteOrder
import Reference.QuicRingTidy
import Reference.QuicSpace

namespace Quic.DropSpaceRecords

abbrev Bytes := Nat → UInt8

def readWord (bytes : Bytes) (offset : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 8 => bytes (offset + i.val))

def writeWord (bytes : Bytes) (offset value : Nat) : Bytes :=
  let encoded := EthLib.Base.ByteOrder.toLE 8 value
  fun i => if h : offset ≤ i ∧ i < offset + 8 then
    encoded[i - offset]'(by omega)
  else bytes i

structure Request where
  connection : Nat
  space : Nat
  deriving DecidableEq, Repr

def decode (request : Bytes) : Request :=
  ⟨readWord request 0, readWord request 8⟩

def spaceOffset (space : Nat) : Nat :=
  Quic.Space.offset (if space = 0 then .initial else if space = 1 then .handshake
    else .applicationData)

def spaceOutstanding (request : Request) : Nat :=
  request.connection + spaceOffset request.space + 488

def flight (request : Request) : Nat := request.connection + 2224

structure Ring where
  records : Nat
  capacity : Nat
  head : Nat
  count : Nat
  deriving DecidableEq, Repr

def ring (state : Bytes) (request : Request) : Ring :=
  ⟨readWord state (request.connection + 2192), readWord state (request.connection + 2200),
    readWord state (request.connection + 2208), readWord state (request.connection + 2216)⟩

def Ring.slot (ring : Ring) (index : Nat) : Nat :=
  RingTidy.slot ring.capacity ring.head index

def Ring.infoOffset (ring : Ring) (index : Nat) : Nat :=
  ring.records + RingTidy.recordSize * ring.slot index + RingTidy.infoOffset

def live (info : Nat) : Bool := info.testBit 24

def inFlight (info : Nat) : Bool := info.testBit 26

def packetSpace (info : Nat) : Nat := info / 65536 % 256

def packetSize (info : Nat) : Nat := info % 65536

def selected (space info : Nat) : Bool := live info && (packetSpace info == space)

def retire (info : Nat) : Nat := info - 2 ^ 24

def retiredFlight (space info : Nat) : Nat :=
  if selected space info && inFlight info then packetSize info else 0

/-- RFC 9002 §6.4 discards the sent-packet recovery state for Initial or
Handshake keys and removes those packets' contribution to bytes in flight.
RFC 9002 §6.3 and RFC 9000 §17.2.5 also require retiring the old Initial
transmissions when Retry restarts sending. This local operation handles the
shared retirement step. The caller handles key, timer, and handshake state.
Both call paths use the same operation regardless of the discarded flag. -/
def sweep (state : Bytes) (request : Request) (ring : Ring) : Nat → Bytes × Nat
  | 0 => (state, 0)
  | i + 1 =>
    let (written, total) := sweep state request ring i
    let offset := ring.infoOffset i
    let info := readWord state offset
    let next := if selected request.space info then writeWord written offset (retire info) else written
    (next, total + retiredFlight request.space info)

def tidy (state : Bytes) (request : Request) (ring : Ring) : Bytes :=
  if ring.count = 0 then state
  else
    let liveAt := fun slot => (state (ring.records + RingTidy.recordSize * slot +
      RingTidy.infoOffset + 3)).toNat.testBit 0
    let head := RingTidy.nextHead liveAt ring.capacity ring.head ring.count
    let count := RingTidy.nextCount liveAt ring.capacity ring.head ring.count
    writeWord (writeWord state (request.connection + 2208) head)
      (request.connection + 2216) count

/-- Unrelated records, keys, retransmission cursors, packet-number state,
congestion control parameters, and persistent-congestion history remain
byte-for-byte unchanged. The selected records are never reported to the
acknowledgement or loss handlers. -/
def run (state requestBytes : Bytes) : Bytes × Nat :=
  let request := decode requestBytes
  let geometry := ring state request
  let (retired, removedBytes) := sweep state request geometry geometry.count
  let accounted := if removedBytes = 0 then retired else
    writeWord retired (flight request) (readWord state (flight request) - removedBytes)
  let cleared := writeWord accounted (spaceOutstanding request) 0
  (tidy cleared request geometry, 0)

end Quic.DropSpaceRecords
