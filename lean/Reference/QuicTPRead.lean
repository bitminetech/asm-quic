import EthLib.Networking.Quic.Varint
import Reference.QuicCidPut

namespace Quic.TPRead

open EthLib.Networking.Quic

abbrev Wire := List UInt8

/-- Connection facts fixed before reading the extension. The role is local. -/
structure Context where
  server : Bool
  retried : Bool
  original : Wire
  initial : Wire
  retry : Wire

/-- Defaults for the received fields retained by this implementation.
    The maximum ACK delay in the connection is measured in microseconds. -/
structure Limits where
  idle : Nat := 0
  udp : Nat := 65527
  maxData : Nat := 0
  localStream : Nat := 0
  remoteStream : Nat := 0
  streams : Nat := 0
  exponent : Nat := 3
  delay : Nat := 25000
  cidLimit : Nat := 2
  deriving DecidableEq, Repr

structure State where
  limits : Limits
  token : Option Wire
  txMax : Nat
  deriving DecidableEq, Repr

structure Pending where
  limits : Limits := {}
  token : Option Wire := none
  seen : List Nat := []

def integer (p : Limits) (id n : Nat) : Option Limits :=
  match id with
  | 1 => some {p with idle := n}
  | 3 => if n ≥ 1200 then some {p with udp := n} else none
  | 4 => some {p with maxData := n}
  | 5 => some {p with localStream := n}
  | 6 => some {p with remoteStream := n}
  | 7 => some p
  | 8 => if n ≤ 2^60 then some {p with streams := n} else none
  | 9 => if n ≤ 2^60 then some p else none
  | 10 => if n ≤ 20 then some {p with exponent := n} else none
  | 11 => if n < 16384 then some {p with delay := n * 1000} else none
  | 14 => if 2 ≤ n then some {p with cidLimit := n} else none
  | _ => none

def matchesID (expected value : Wire) : Bool :=
  value.length ≤ CidPut.wireLimit && value == expected

/-- RFC 9000 §§7.3, 18.2. Track duplicates of every recognized ID.
    The local profile ignores the contents of a server's preferred address. -/
def accept (c : Context) (p : Pending) (id : Nat) (value : Wire) : Option Pending := do
  if 16 < id then return p
  guard (id ∉ p.seen)
  let q := {p with seen := id :: p.seen}
  match id with
  | 0 => guard (!c.server && matchesID c.original value)
         return q
  | 2 => guard (!c.server && value.length == 16)
         return {q with token := some value}
  | 12 => guard value.isEmpty
          return q
  | 13 => guard (!c.server)
          return q
  | 15 => guard (matchesID c.initial value)
          return q
  | 16 => guard (!c.server && c.retried && matchesID c.retry value)
          return q
  | _ =>
    let (n, []) ← (Varint.decodeList value).toOption | none
    let updated ← integer p.limits id n.val
    return {q with limits := updated}

/-- The parameter ID and length may use any permitted varint width. -/
def field (wire : Wire) : Option (Nat × Wire × Wire) := do
  let (id, xs) ← (Varint.decodeList wire).toOption
  let (len, body) ← (Varint.decodeList xs).toOption
  let value := body.take len.val
  guard (value.length = len.val)
  return (id.val, value, body.drop len.val)

def complete (c : Context) (p : Pending) : Bool :=
  p.seen.contains 15 && (c.server ||
    (p.seen.contains 0 && (!c.retried || p.seen.contains 16)))

/-- Each nonempty iteration consumes at least the ID and length bytes. -/
def parse (c : Context) : Nat → Pending → Wire → Option Pending
  | _, p, [] => if complete c p then some p else none
  | 0, _, _ :: _ => none
  | fuel + 1, p, head :: tail => do
    let (id, value, rest) ← field (head :: tail)
    let q ← accept c p id value
    parse c fuel q rest

def commit (before : State) (p : Pending) : State :=
  ⟨p.limits, p.token.orElse (fun _ => before.token), max before.txMax p.limits.maxData⟩

/-- A transport parameter error leaves the connection as it was at entry. -/
def reference (c : Context) (before : State) (wire : Wire) : Nat × State :=
  match parse c (wire.length / 2) {} wire with
  | none => (8, before)
  | some p => (0, commit before p)

end Quic.TPRead
