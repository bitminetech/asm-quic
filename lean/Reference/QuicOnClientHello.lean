import Reference.QuicOnEE
import Reference.QuicRd8
import Reference.QuicSigalgsOk

namespace Quic.OnClientHello
open Quic.TPRead (Wire Context)
open Quic.OnEE (word extension malformed noALPN missing)

def illegal : Nat := 0x12f
def handshake : Nat := 0x128
def version : Nat := 0x146
def protocol : Nat := 10

def byte : Wire → Option (Nat × Wire)
  | [] => none
  | b :: rest => (Rd8.reference 1 b).map (·,rest)

/-- Exact two-byte elements. An odd final byte is a decode error even
    when a supported value has already appeared. -/
def pairs : Wire → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let v ← Rd16.reference 2 a b
    return v :: (← pairs rest)

def exactList (read : Wire → Option (Nat × Wire)) (wire : Wire) : Option Wire := do
  let (n,body) ← read wire
  guard (n = body.length)
  return body

structure Share where
  group : Nat
  offset : Nat
  count : Nat
  deriving DecidableEq, Repr

def choose (prior : Option Share) (group start count : Nat) : Option Share :=
  if group = 29 ∧ count = 32 then some ⟨29,start,32⟩
  else if group = 23 ∧ count = 65 ∧ prior.map Share.group ≠ some 29 then some ⟨23,start,65⟩
  else prior

/-- A KeyShareEntry has the same two 16-bit fields and bounded data
    layout as an extension. Offsets are relative to the message body. -/
def shares : Nat → Nat → Option Share → Wire → Option (Option Share)
  | _, _, prior, [] => some prior
  | 0, _, _, _ :: _ => none
  | fuel+1, off, prior, b :: bs => do
    let (group,key,rest) ← extension (b::bs)
    shares fuel (off+4+key.length) (choose prior group (off+4) key.length) rest

structure Offers where
  tls13 : Bool := false
  cipher : Bool := false
  signature : Bool := false
  alpn : Bool := false
  x25519 : Bool := false
  p256 : Bool := false
  share : Option Share := none
  params : Option Wire := none
  deriving DecidableEq, Repr

def offer (q : Offers) (tag off : Nat) (value : Wire) : Option Offers := do
  match tag with
  | 43 =>
    let vs ← pairs (← exactList byte value)
    return {q with tls13 := q.tls13 || vs.contains 0x0304}
  | 10 =>
    let gs ← pairs (← exactList word value)
    return {q with x25519 := q.x25519 || gs.contains 29, p256 := q.p256 || gs.contains 23}
  | 51 =>
    let ks ← exactList word value
    let best ← shares (ks.length/4) (off+2) q.share ks
    return {q with share := best}
  | 13 =>
    guard (value.length ≤ 4080)
    return {q with signature := q.signature || SigalgsOk.offersP256 value}
  | 16 =>
    guard (value.length ≤ 4080)
    return {q with alpn := q.alpn || AlpnLibp2p.offersLibp2p value}
  | 57 =>
    guard q.params.isNone
    return {q with params := some value}
  | _ => return q

def scan : Nat → Nat → Offers → Wire → Option Offers
  | _, _, q, [] => some q
  | 0, _, _, _ :: _ => none
  | fuel+1, off, q, b :: bs => do
    let (tag,value,rest) ← extension (b::bs)
    let next ← offer q tag (off+4) value
    scan fuel (off+4+value.length) next rest

def decode {α : Type} : Option α → Except Nat α
  | none => .error malformed
  | some x => .ok x

def parse (wire : Wire) : Except Nat Offers := do
  let (legacy,xs) ← decode (word wire)
  if legacy ≠ 0x0303 then throw illegal
  let (sid,ys) ← decode (byte (xs.drop 32))
  if sid ≠ 0 then throw protocol
  let (n,body) ← decode (word ys)
  if body.length < n then throw malformed
  let suites ← decode (pairs (body.take n))
  let (methods,zs) ← decode (byte (body.drop n))
  if methods ≠ 1 then throw illegal
  let (method,tail) ← decode (byte zs)
  if method ≠ 0 then throw illegal
  let exts ← decode (exactList word tail)
  decode (scan (exts.length/4) (41+n) {cipher := suites.contains 0x1301} exts)

inductive Selection where
  | accept (share : Share)
  | retry (group : Nat)
  deriving DecidableEq, Repr

def selectGroup (sentRetry : Bool) (q : Offers) : Except Nat Selection := do
  if let some key := q.share then return .accept key
  if sentRetry then throw illegal
  if q.x25519 then return .retry 29
  if q.p256 then return .retry 23
  throw handshake

def decideOffer (sentRetry : Bool) (q : Offers) : Except Nat (Selection × Wire) := do
  if !q.tls13 then throw version
  if !q.cipher || !q.signature then throw handshake
  if !q.alpn then throw noALPN
  let some params := q.params | throw missing
  let result ← selectGroup sentRetry q
  return (result,params)

def prepare (sentRetry : Bool) (wire : Wire) : Except Nat (Selection × Wire) :=
  (parse wire).bind (decideOffer sentRetry)

structure State where
  transport : TPRead.State
  selected : Option Selection
  deriving DecidableEq, Repr

/-- Selection and transport limits are published together. A retry is a
    successful negotiation decision carried in the result. -/
def reference (ctx : Context) (sentRetry : Bool) (before : State) (wire : Wire) : Nat × State :=
  match prepare sentRetry wire with
  | .error code => (code,before)
  | .ok (choice,payload) =>
    let (code,limits) := TPRead.reference ctx before.transport payload
    if code = 0 then (0,⟨limits,some choice⟩) else (code,before)

end Quic.OnClientHello
