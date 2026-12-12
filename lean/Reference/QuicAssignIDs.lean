import EthLib.Networking.Quic.Frame

namespace Quic.AssignIDs

open EthLib.Networking.Quic

abbrev Word := BitVec 64

/-- The connection list is in reverse opening order. An absent ID is a
locally initiated bidirectional stream awaiting credit. -/
structure Stream where
  slot : Nat
  id : Option Varint
  deriving DecidableEq, Repr

structure Input where
  server : Bool
  opened : Nat
  peerLimit : Varint
  newestFirst : List Stream
  deriving DecidableEq, Repr

def Valid (input : Input) : Prop :=
  (Frame.Frame.maxStreams false input.peerLimit).Valid ∧
  input.opened ≤ input.peerLimit.val ∧
  (input.newestFirst.map Stream.slot).Nodup

structure Assignment where
  slot : Nat
  id : Nat
  deriving DecidableEq, Repr

structure Outcome where
  opened : Nat
  assignments : List Assignment
  deriving DecidableEq, Repr

/-- RFC 9000 §§2.1, 4.6 and 19.11. Use the oldest pending locally initiated
bidirectional streams, subject to the peer's cumulative limit. The ID is
four times the ordinal plus the initiator bit. -/
def reference (input : Input) : Outcome :=
  let pending := input.newestFirst.reverse.filter (fun s => s.id.isNone)
  let eligible := pending.take (input.peerLimit.val - input.opened)
  let initiator := if input.server then 1 else 0
  let assignments := eligible.zipIdx input.opened |>.map fun (stream, ordinal) =>
    ⟨stream.slot, 4 * ordinal + initiator⟩
  ⟨input.opened + assignments.length, assignments⟩

end Quic.AssignIDs
