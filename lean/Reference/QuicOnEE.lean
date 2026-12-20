import Reference.QuicRd16
import Reference.QuicAlpnLibp2p
import Reference.QuicTPRead

namespace Quic.OnEE
open Quic.TPRead (Wire Context State)

def malformed : Nat := 0x132
def noALPN : Nat := 0x178
def missing : Nat := 0x16d

/-- A cursor read leaves all trailing extension bytes available. -/
def word : Wire → Option (Nat × Wire)
  | hi :: lo :: tail => (Rd16.reference 2 hi lo).map (·, tail)
  | _ => none

def extension (wire : Wire) : Option (Nat × Wire × Wire) := do
  let (tag, xs) ← word wire
  let (n, body) ← word xs
  guard (n ≤ body.length)
  return (tag, body.take n, body.drop n)

structure Pending where
  negotiated : Bool := false
  params : Option Wire := none

/-- The singleton libp2p ALPN list occupies exactly nine bytes.
    Keep the parameter bytes until the entire extension block is accepted. -/
def accept (p : Pending) (tag : Nat) (value : Wire) : Except Nat Pending :=
  match tag with
  | 16 =>
    if value.length != 9 || !AlpnLibp2p.offersLibp2p value then .error noALPN
    else if p.negotiated then .error malformed
    else .ok {p with negotiated := true}
  | 57 =>
    if p.params.isSome then .error malformed
    else .ok {p with params := some value}
  | _ => .ok p

def finish (p : Pending) : Except Nat Wire :=
  if p.negotiated then
    match p.params with
    | some data => .ok data
    | none => .error missing
  else .error noALPN

def scan : Nat → Pending → Wire → Except Nat Wire
  | _, p, [] => finish p
  | 0, _, _ :: _ => .error malformed
  | n+1, p, b :: bs =>
    match extension (b :: bs) with
    | none => .error malformed
    | some (tag, value, rest) =>
      match accept p tag value with
      | .error code => .error code
      | .ok q => scan n q rest

def parameters (wire : Wire) : Except Nat Wire :=
  match word wire with
  | some (n, body) =>
    if n = body.length then scan (n / 4) {} body else .error malformed
  | none => .error malformed

def reference (c : Context) (before : State) (wire : Wire) : Nat × State :=
  match parameters wire with
  | .error code => (code, before)
  | .ok data => TPRead.reference c before data

end Quic.OnEE
