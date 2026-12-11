import EthLib.Base.ByteOrder
import Reference.QuicSpace

namespace Quic.RecordGone

/-- Byte offsets are relative to the base of the corresponding argument. -/
abbrev Bytes := Nat → UInt8

def readLE (bytes : Bytes) (offset width : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin width => bytes (offset + i.val))

def putWord (bytes : Bytes) (offset value : Nat) : Bytes :=
  let word := EthLib.Base.ByteOrder.toLE 8 value
  fun i => if h : offset ≤ i ∧ i < offset + 8 then
    word[i - offset]'(by omega)
  else bytes i

structure Request where
  connection : Nat
  record : Nat
  acknowledged : Bool
  deriving DecidableEq, Repr

def request (input : Bytes) : Request :=
  ⟨readLE input 0 8, readLE input 8 8, readLE input 16 8 == 1⟩

def info (state : Bytes) (req : Request) : Nat :=
  readLE state (req.record + 16) 8

def flag (info flag : Nat) : Bool :=
  info / (2 ^ (24 + flag)) % 2 == 1

def packetSpace (info : Nat) : Nat := info / 2^16 % 256

def frameCount (info : Nat) : Nat := info / 2^32 % 256

def packetSize (info : Nat) : Nat := info % 2^16

def spaceOffset (space : Nat) : Nat :=
  Quic.Space.offset (if space = 0 then .initial else if space = 1 then .handshake
    else .applicationData)

def flightOffset (req : Request) : Nat := req.connection + 2224

def elicitingOffset (req : Request) (packedInfo : Nat) : Nat :=
  req.connection + spaceOffset (packetSpace packedInfo) + 488

/-- RFC 9002 B.5 and B.8 remove the sent byte count for an in-flight packet.
The repository also retires the record in place and accounts for ack-eliciting
packets by number space. All three updates precede any frame accounting. -/
def account (state : Bytes) (req : Request) : Bytes :=
  let packedInfo := info state req
  let retired := putWord state (req.record + 16) (packedInfo - 2^24)
  let flight := flightOffset req
  let afterFlight := if flag packedInfo 2 then
    putWord retired flight (readLE state flight 8 - packetSize packedInfo)
  else retired
  let eliciting := elicitingOffset req packedInfo
  if flag packedInfo 1 then
    putWord afterFlight eliciting (readLE state eliciting 8 - 1)
  else afterFlight

structure FrameCall where
  connection : Nat
  space : Nat
  reference : Nat
  acknowledged : Bool
  deriving DecidableEq, Repr

def frameCalls (state : Bytes) (req : Request) : List FrameCall :=
  let packedInfo := info state req
  (List.range (frameCount packedInfo)).map fun index =>
    ⟨req.connection, packetSpace packedInfo, req.record + 24 + 16 * index,
      req.acknowledged⟩

/-- The frame handler consumes the current state and the requested frame,
which is at the specified state-relative byte offset. The contract of that
handler is a separate composition obligation at the linked call target. -/
def retire (runFrame : Bytes → FrameCall → Bytes) (state input : Bytes) : Bytes × Nat :=
  let req := request input
  ((frameCalls state req).foldl runFrame (account state req), 0)

end Quic.RecordGone
