import EthLib.Networking.Quic.Frame
import Reference.QuicConnDrain

namespace Quic.FrameClose

open EthLib.Networking.Quic

abbrev Word := BitVec 64

/-- The dispatch loop checks the shortest type encoding and packet space.
    The transport cursor follows the type. The application cursor includes
    it. ETHLIB consumes the entire reason and may leave a packet suffix. -/
def peerCode (app : Bool) (wire : List UInt8) : Option Word :=
  match Frame.decodeBody (if app then 29 else 28) (if app then wire.drop 1 else wire) with
  | .ok (.connectionClose code _ _, _) => some (BitVec.ofNat 64 code.val)
  | _ => none

structure Snapshot where
  state : Word
  flags : Word
  now : Word
  smooth : Word
  variance : Word
  maxDelay : Word

structure Update where
  reason : Word
  drain : Option ConnDrain.Transition

/-- A complete close records QUIC_ERR_PEER before applying the RFC 9000
    §10.2.2 transition. A malformed body leaves the entire slot alone. -/
def receive (s : Snapshot) : Option Word → Word × Option Update
  | none => (2, none)
  | some error =>
    let (status, drain) := ConnDrain.reference s.state s.flags error s.now s.smooth s.variance s.maxDelay
    (status, some ⟨2, drain⟩)

def reference (s : Snapshot) (app : Bool) (wire : List UInt8) :=
  receive s (peerCode app wire)

end Quic.FrameClose
