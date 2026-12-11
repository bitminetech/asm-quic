import Std

namespace Quic.OnDatagram

def maxDatagram : Nat := 1200

structure Amplification where
  server : Bool
  validated : Bool
  received : Nat
  sent : Nat

def blocked (a : Amplification) : Bool :=
  a.server && !a.validated && decide (3 * a.received < a.sent + maxDatagram)

/-- Narrow observation of receive processing. The caller of the existing timer
owns expiry. A packet-processing call supplies the post-packet validation
and sent counters. The receiver credits only the first attributable match. -/
structure Receipt where
  firstMatch : Option Amplification
  byteCount : Nat
  validatedAfterPackets : Bool
  sentAfterPackets : Nat
  liveAfterPackets : Bool

def creditedBytes (r : Receipt) : Option Nat :=
  r.firstMatch.map (fun a => a.received + r.byteCount)

def requestsRetiming (r : Receipt) : Bool :=
  match r.firstMatch with
  | none => false
  | some before =>
    let after : Amplification :=
      ⟨before.server, r.validatedAfterPackets, before.received + r.byteCount, r.sentAfterPackets⟩
    r.liveAfterPackets && blocked before && !blocked after

end Quic.OnDatagram
