import EthLib.Networking.Quic.Varint

namespace Quic.RxLimits

abbrev Word := BitVec 64

/-- The first invalid STREAM end, from the pinned ETHLIB QUIC integer width.
RFC 9000 §19.8 allows FLOW_CONTROL_ERROR for that case. -/
def endLimit : Nat := EthLib.Networking.Quic.Varint.capacity 3

abbrev noFinal : Word := -1

structure ReceiveState where
  streamSeen : Word
  streamFinal : Word
  streamMax : Word
  connectionSeen : Word
  connectionMax : Word
  deriving DecidableEq, Repr

structure Request where
  endOffset : Word
  declaresFinal : Word
  deriving DecidableEq, Repr

inductive Decision where
  | accepted
  | flowControl
  | finalSize
  deriving DecidableEq, Repr

def Decision.transportError : Decision → Word
  | .accepted => 0
  | .flowControl => 3
  | .finalSize => 6

structure Outcome where
  decision : Decision
  state : ReceiveState
  deriving DecidableEq, Repr

/-- RFC 9000 §§4.1, 4.5, 19.4 and 19.8. A stream's highest offset (or its
declared final size) accounts for its share of connection credit. Use natural
arithmetic to account for only additional bytes and avoid word wraparound. -/
def reference (s : ReceiveState) (r : Request) : Outcome :=
  let endOffset := r.endOffset.toNat
  let terminal := r.declaresFinal ≠ 0
  let finalKnown := s.streamFinal ≠ noFinal
  let nextStream := max endOffset s.streamSeen.toNat
  let nextConnection := s.connectionSeen.toNat + (nextStream - s.streamSeen.toNat)
  if endLimit ≤ endOffset then ⟨.flowControl, s⟩
  else if (finalKnown ∧ (s.streamFinal.toNat < endOffset ∨
      (terminal ∧ s.streamFinal ≠ r.endOffset))) ∨
      (terminal ∧ endOffset < s.streamSeen.toNat) then ⟨.finalSize, s⟩
  else if s.streamMax.toNat < endOffset ∨
      (s.streamSeen.toNat < endOffset ∧ s.connectionMax.toNat < nextConnection)
      then ⟨.flowControl, s⟩
  else ⟨.accepted, {
    s with
      streamSeen := BitVec.ofNat 64 nextStream
      connectionSeen := BitVec.ofNat 64 nextConnection
      streamFinal := if terminal then r.endOffset else s.streamFinal }⟩

end Quic.RxLimits
