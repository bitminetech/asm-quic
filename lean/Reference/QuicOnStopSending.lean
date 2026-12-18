import Reference.QuicPeerStream
import Reference.QuicStreamResetLocal

namespace Quic.OnStopSending

open Quic.HeapAlloc
open EthLib.Networking.Quic (Varint)
open EthLib.Networking.Quic.Frame (Frame)

/-- ETHLIB supplies the wire fields. RFC 9000 §§3.5 and 19.5 govern the
    first peer reset. Stream flags, notification policy, error fields and
    queue ownership follow asm-quic 175c61ce327d1833df250640d3c5a8a30013df43. -/
def frame (id code : Varint) : Frame := .stopSending id code

def peerCode (stream code : Nat) : Write := ⟨stream + 56, 8, code⟩

def resetFlags (flags : BitVec 64) :=
  let reset := flags ||| 2560
  if flags.getLsbD 14 then reset else reset ||| 8

def update (o : PeerStream.Outcome) (code : Varint) : Bytes :=
  let flags := StreamResetLocal.flags o.arena o.offset
  let write : Write := ⟨StreamDrop.flagsField o.offset, 8, (resetFlags flags).toNat⟩
  write.apply ((StreamResetLocal.recordCode o.offset code.val).apply
    ((peerCode o.offset code.val).apply o.arena))

def process (o : PeerStream.Outcome) :=
  o.offset ≠ 0 ∧ StreamResetLocal.already o.arena o.offset = false

def Result (n : Nat) (o : PeerStream.Outcome) (code : Varint)
    (tx rx : List Nat) (final : Bytes) : Prop :=
  if o.offset = 0 then final = o.arena
  else if StreamResetLocal.already o.arena o.offset then final = o.arena
  else StreamDrop.Result n o.offset (update o code) tx rx final

def reference (l : PeerStream.Layout) (n : Nat) (m : Bytes) (xs : List Nat)
    (id code : Varint) (tx rx : List Nat) (error offset : Nat) (final : Bytes) : Prop :=
  let out := PeerStream.reference l m xs id
  error = out.error ∧ offset = out.offset ∧ Result n out code tx rx final

def status : BitVec 64 := 0

end Quic.OnStopSending
