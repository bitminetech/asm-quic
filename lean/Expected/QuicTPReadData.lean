import Reference.QuicTPRead
import Reference.QuicHeapAlloc

namespace Quic.TPRead.Registered
open Quic.HeapAlloc (Bytes readLE)

/-- Offsets from the connection base, through the complete C_TX_MAX word. -/
def extent : Nat := 2120

def octets (m : Bytes) (base count : Nat) : Wire :=
  (List.range count).map (fun i => m (base + i))

def cid (m : Bytes) (base : Nat) : Wire :=
  octets m (base + 8) (min CidPut.wireLimit (readLE m base 8))

def context (m : Bytes) : Context :=
  ⟨readLE m 16 8 == 1, (readLE m 72 8).testBit 11,
    cid m 232, cid m 264, cid m 296⟩

def limits (m : Bytes) : Limits :=
  ⟨readLE m 2040 8, readLE m 2048 8, readLE m 2056 8, readLE m 2064 8,
    readLE m 2072 8, readLE m 2080 8, readLE m 2088 8, readLE m 2096 8, readLE m 2104 8⟩

def state (m : Bytes) : State :=
  ⟨limits m, if (readLE m 72 8).testBit 16 then some (octets m 144 16) else none,
    readLE m 2112 8⟩

/-- Only IDs used by this role have a length precondition. -/
structure Valid (m : Bytes) : Prop where
  role : readLE m 16 8 ≤ 1
  initial : readLE m 264 8 ≤ CidPut.wireLimit
  original : (context m).server = false → readLE m 232 8 ≤ CidPut.wireLimit
  retry : (context m).server = false → (context m).retried = true →
    readLE m 296 8 ≤ CidPut.wireLimit

def resultWords (s : State) : List Nat :=
  let l := s.limits
  [l.idle, l.udp, l.maxData, l.localStream, l.remoteStream, l.streams,
    l.exponent, l.delay, l.cidLimit, s.txMax]

/-- Publish the token flag only when a new token was received. -/
def publish (m : Bytes) (p : Pending) (i : Nat) : UInt8 :=
  if 2040 ≤ i ∧ i < extent then
    let words := resultWords (commit (state m) p)
    let word := words[(i - 2040) / 8]?.getD 0
    UInt8.ofNat (word / 256 ^ ((i - 2040) % 8))
  else
    match p.token with
    | none => m i
    | some bytes =>
      if i = 74 then m i ||| 1
      else if 144 ≤ i ∧ i < 160 then bytes[i - 144]?.getD (m i)
      else m i

/-- Defined on the whole memory view, including padding and inaccessible
    portions. Only the connection prefix is needed to compute the result. -/
def after (m : Bytes) (wire : Wire) : Bytes :=
  match parse (context m) (wire.length / 2) {} wire with
  | none => m
  | some p => publish m p

def outcome (m post : Bytes) (wire : Wire) (status : Nat) :=
  status = (reference (context m) (state m) wire).1 ∧
    ∀ i < extent, post i = after m wire i

end Quic.TPRead.Registered
