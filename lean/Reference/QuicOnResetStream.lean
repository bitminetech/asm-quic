import Reference.QuicPeerStream
import Reference.QuicStreamDrop
import Requirements.QuicRxLimits

namespace Quic.OnResetStream

open Quic.HeapAlloc
open EthLib.Networking.Quic (Varint)
open EthLib.Networking.Quic.Frame (Frame)

/-- The three decoded RESET_STREAM fields in wire order (RFC 9000 §19.4). -/
def frame (id code size : Varint) : Frame := .resetStream id code size

def credit (m : Bytes) (conn stream : Nat) : RxLimits.ReceiveState :=
  let word := fun off => BitVec.ofNat 64 (readLE m off 8)
  ⟨word (stream + RxLimits.streamSeenOffset), word (stream + RxLimits.streamFinalOffset),
   word (stream + RxLimits.streamMaxOffset), word (conn + RxLimits.connectionSeenOffset),
   word (conn + RxLimits.connectionMaxOffset)⟩

def declaration (size : Varint) : RxLimits.Request := ⟨BitVec.ofNat 64 size.val, 1⟩

def limits (o : PeerStream.Outcome) (conn : Nat) (size : Varint) :=
  RxLimits.reference (credit o.arena conn o.offset) (declaration size)

def checkSize (o : PeerStream.Outcome) : Prop :=
  o.offset ≠ 0 ∧ StreamDrop.receiveDone o.arena o.offset = false

instance (o : PeerStream.Outcome) : Decidable (checkSize o) := by unfold checkSize; infer_instance

def accepted (o : PeerStream.Outcome) (conn : Nat) (size : Varint) :=
  checkSize o ∧ (limits o conn size).decision = .accepted

instance (o : PeerStream.Outcome) (conn : Nat) (size : Varint) :
    Decidable (accepted o conn size) := by unfold accepted; infer_instance

def transport (o : PeerStream.Outcome) (conn : Nat) (size : Varint) : Nat :=
  if checkSize o then (limits o conn size).decision.transportError.toNat else o.error

/-- RFC 9000 §§4.1 and 4.5. On acceptance account for the final size
    exactly once, using the receive-credit reference for the new totals. -/
def credited (o : PeerStream.Outcome) (conn : Nat) (size : Varint) : Bytes :=
  let q := (limits o conn size).state
  let seen : Write := ⟨o.offset + RxLimits.streamSeenOffset, 8, q.streamSeen.toNat⟩
  let charged : Write := ⟨conn + RxLimits.connectionSeenOffset, 8, q.connectionSeen.toNat⟩
  let final : Write := ⟨o.offset + RxLimits.streamFinalOffset, 8, q.streamFinal.toNat⟩
  final.apply (charged.apply (seen.apply o.arena))

def done (m : Bytes) (conn stream finalSize : Nat) : Nat :=
  readLE m (conn + 2144) 8 + (finalSize - readLE m (stream + 312) 8)

def resetFlags (flags : BitVec 64) : BitVec 64 :=
  (flags ||| 264) &&& ~~~(4 : BitVec 64)

/-- Local delivery and notification policy from the stream contract and
    state layout at d4b53e93ee459c1381084bb9ae2564fe0fb13109. -/
def update (o : PeerStream.Outcome) (conn : Nat) (code size : Varint) : Bytes :=
  let m := credited o conn size
  let peerCode : Write := ⟨o.offset + 56, 8, code.val⟩
  let total : Write := ⟨conn + 2144, 8, done m conn o.offset size.val⟩
  let delivered : Write := ⟨o.offset + 312, 8, size.val⟩
  let flags := StreamDrop.flagsField o.offset
  let notify : Write := ⟨flags, 8, (resetFlags (BitVec.ofNat 64 (readLE m flags 8))).toNat⟩
  notify.apply (delivered.apply (total.apply (peerCode.apply m)))

def Result (n : Nat) (o : PeerStream.Outcome) (conn : Nat) (code size : Varint)
    (rx : List Nat) (final : Bytes) : Prop :=
  if accepted o conn size then
    ∃ writes, StreamDropRx.Releases n o.offset (update o conn code size) rx writes final
  else final = o.arena

def reference (l : PeerStream.Layout) (n : Nat) (m : Bytes) (xs : List Nat)
    (id code size : Varint) (rx : List Nat) (error offset : Nat) (final : Bytes) : Prop :=
  let o := PeerStream.reference l m xs id
  error = transport o l.base.conn size ∧ offset = o.offset ∧
    Result n o l.base.conn code size rx final

def status : BitVec 64 := 0

end Quic.OnResetStream
