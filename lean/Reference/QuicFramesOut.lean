import Reference.QuicAppFrames
import Reference.QuicAckFrame
import Reference.QuicAppPending
import Reference.QuicVput2

namespace Quic.FramesOut
open Reference.AppPending (noSlot)

structure Request where
  start : Nat
  space : Nat
  phase : UInt64
  now : Nat
  received : Nat
  ranges : List AckFrame.Interval
  handshakeKeys : UInt64
  appKeys : UInt64
  error : UInt64
  crypto : List UInt8
  application : AppFrames.Request
  entries : List AppFrames.Entry
  errorBound : error.toNat < 2^62
  cryptoBound : crypto.length < 2^48

structure State where
  app : AppFrames.State
  ackCount : UInt64
  ackAt : UInt64
  sent : UInt64

def State.room (s : State) (q : Request) := 1184 - (q.start + s.app.wire.length)

def pendingStream : AppFrames.Entry → Reference.AppPending.Stream
  | .unassigned _ => ⟨noSlot,0,0,0,0,0⟩
  | .assigned st =>
    ⟨st.source.id.toBitVec,st.flags.toBitVec,BitVec.ofNat 64 st.losses.count,
      st.source.sent.toBitVec,BitVec.ofNat 64 st.source.queue.written,BitVec.ofNat 64 st.source.txMax⟩

def pendingConnection (q : Request) (s : State) : Reference.AppPending.Connection :=
  ⟨q.phase.toBitVec,q.appKeys.toBitVec,s.app.flags.toBitVec,(s.app.retirement q.application).toBitVec,
    BitVec.ofNat 64 s.app.connSent,BitVec.ofNat 64 q.application.connMax⟩

def piggyback (q : Request) (s : State) :=
  Reference.AppPending.pending (pendingConnection q s) (q.entries.map pendingStream) 0

def ackDue (q : Request) (s : State) : Bool :=
  (s.app.gate.spaceFlags &&& 16) != 0 ||
    (s.ackCount != 0 && (q.space != 2 || decide (s.ackAt.toNat ≤ q.now) || piggyback q s))

def ackInput (q : Request) (r : AckFrame.Interval) (rs : List AckFrame.Interval) : AckFrame.Input :=
  ⟨q.start,q.now,q.space,q.received,r,rs⟩

def ackBytes (q : Request) (s : State) : List UInt8 :=
  match q.ranges with
  | [] => []
  | first :: rest =>
    if ackDue q s then
      match AckFrame.reference (ackInput q first rest) with
      | .ok bytes => bytes
      | .error _ => []
    else []

def ack (q : Request) (s : State) : State :=
  let bytes := ackBytes q s
  if bytes.isEmpty then s else
    {s with
      ackCount := 0, ackAt := 0xffffffffffffffff,
      app := {s.app with wire := bytes, gate := {s.app.gate with spaceFlags := s.app.gate.spaceFlags &&& (~~~16)}}}

def lastClose (q : Request) : Bool :=
  q.space == 2 || ((q.appKeys &&& 2) == 0 &&
    (q.space == 1 || (q.handshakeKeys &&& 2) == 0 || (q.handshakeKeys &&& 4) != 0))

def closeBytes (q : Request) (flags : UInt64) : List UInt8 :=
  if flags &&& 1024 = 0 then 28 :: Vput.encode q.error q.errorBound ++ [0,0]
  else if q.space = 2 then 29 :: Vput.encode q.error q.errorBound ++ [0]
  else [28,12,0,0]

def closing (q : Request) (s : State) : State :=
  if s.app.flags &&& 512 ≠ 0 ∧ 24 ≤ s.room q then
    {s with app := {s.app with
      wire := closeBytes q s.app.flags,
      flags := if lastClose q then s.app.flags &&& (~~~512) else s.app.flags}}
  else s

def amount (q : Request) (s : State) :=
  min (q.crypto.length - s.sent.toNat) (s.room q - 11)

theorem amountBound (q : Request) (s : State) : amount q s < 16384 := by
  unfold amount State.room
  omega

def cryptoBytes (q : Request) (s : State) (h : s.sent.toNat < q.crypto.length) :=
  6 :: Vput.encode s.sent (by have := q.cryptoBound; omega) ++
    Vput2.encode (UInt64.ofNat (amount q s)) (by have := amountBound q s; simp; omega) ++
    (q.crypto.drop s.sent.toNat).take (amount q s)

def cryptoRef (q : Request) (s : State) :=
  AddRef.pack 1 0 0 0 ((BitVec.ofNat 64 (amount q s) <<< 48) ||| s.sent.toBitVec)

def marked (g : MayElicit.Input) (packet : StreamOut.Packet) : StreamOut.Packet :=
  fun i => if 40 ≤ i ∧ i < 48 then
    AddRef.littleEndianByte (Elicit.mark g.packetFlags.toBitVec) (i-40) else packet i

def crypto (q : Request) (s : State) : State :=
  if h : s.sent.toNat < q.crypto.length ∧
      MayElicit.allowed {s.app.gate with needsReference := 1} ∧ 11 < s.room q then
    let pkt := AddRef.append s.app.packet s.app.gate.referenceCount.toNat (cryptoRef q s)
    {s with
      sent := s.sent + UInt64.ofNat (amount q s),
      app := {s.app with
        gate := StreamOut.nextGate s.app.gate, packet := marked s.app.gate pkt,
        wire := s.app.wire ++ cryptoBytes q s h.1}}
  else s

def appInput (q : Request) (s : State) : AppFrames.Request :=
  {q.application with
    skip := (q.start + s.app.wire.length) % 8, room := s.room q,
    roomBound := by unfold State.room; omega}

def application (q : Request) (s : State) : State :=
  if q.space = 2 ∧ q.phase = 2 then
    let t := AppFrames.reference (appInput q s) q.entries s.app.flags s.app.pending
      s.app.connSent s.app.gate s.app.packet
    {s with app := {t with wire := s.app.wire ++ t.wire}}
  else s

def probed (g : MayElicit.Input) := {g with spaceFlags := g.spaceFlags &&& (~~~8)}

def ping (q : Request) (s : State) : State :=
  if s.app.gate.packetFlags &&& 2 ≠ 0 then
    {s with app := {s.app with gate := probed s.app.gate}}
  else if (s.app.gate.spaceFlags &&& 8 ≠ 0 ∨ (q.space = 2 ∧ s.app.flags &&& 8192 ≠ 0)) ∧
      0 < s.room q ∧ MayElicit.allowed {s.app.gate with needsReference := 0} then
    {s with app := {s.app with
      flags := s.app.flags &&& (~~~8192), wire := s.app.wire ++ [1],
      gate := probed {s.app.gate with packetFlags := UInt64.ofBitVec (Elicit.mark s.app.gate.packetFlags.toBitVec)},
      packet := marked s.app.gate s.app.packet}}
  else s

/-- Start with the packet header already in place. The result wire contains
    only the bytes committed after the header, in transmission order. -/
def reference (q : Request) (s : State) : State :=
  if q.phase = 3 then closing q s
  else ping q (application q (crypto q (ack q s)))

end Quic.FramesOut
