import Reference.QuicNextRxKeys

namespace Quic.KeyUpdate

structure Input where
  role : BitVec 64
  phase : BitVec 64
  client : List UInt8
  server : List UInt8
  currentRx : List UInt8
  nextRx : List UInt8
  txHP : List UInt8

def Valid (x : Input) :=
  (x.role = 0 ∨ x.role = 1) ∧ (x.phase = 0 ∨ x.phase = 1) ∧
  x.client.length = 32 ∧ x.server.length = 32 ∧ x.currentRx.length = 48 ∧
  x.nextRx.length = 48 ∧ x.txHP.length = 16

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

def secret (x : Input) : Side → List UInt8
  | .client => x.client
  | .server => x.server

def request (x : Input) (d : Side) : Quic.ExpandLabel.Input :=
  ⟨secret x d,Quic.NextRxKeys.label,[],32⟩

def updated (x : Input) (d : Side) := Quic.ExpandLabel.reference (request x d)

def own (x : Input) := if x.role = 0 then updated x .client else updated x .server

def transmit (x : Input) := (Quic.DeriveKeys.reference (own x)).take 32 ++ x.txHP

def upcoming (x : Input) : Quic.NextRxKeys.Input :=
  ⟨x.role,updated x .client,updated x .server,(x.nextRx.drop 32).take 16⟩

structure Result where
  client : List UInt8
  server : List UInt8
  previous : List UInt8
  rx : List UInt8
  tx : List UInt8
  nextRx : List UInt8
  phase : BitVec 64
  packetNumber : BitVec 64
  sent : BitVec 64

/-- The next receive record becomes current before deriving its successor. -/
def reference (x : Input) : Result :=
  ⟨updated x .client,updated x .server,x.currentRx,x.nextRx,transmit x,
    Quic.NextRxKeys.reference (upcoming x),x.phase ^^^ 1,(-1),0⟩

end Quic.KeyUpdate
