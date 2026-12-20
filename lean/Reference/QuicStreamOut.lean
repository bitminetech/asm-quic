import Reference.QuicStreamFrame
import Reference.QuicStreamRef
import Reference.QuicStreamIndex

namespace Quic.StreamOut

/-- A half-open interval in the four-entry retransmission table. -/
structure Range where
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Losses where
  count : Nat
  slot : Nat → Range

/-- The old tail slot stays intact on deletion, just as in ranges_remove.
    The first slot has already advanced before the shift. -/
def Losses.advance (ls : Losses) (n : Nat) : Losses :=
  let first := ls.slot 0
  let updated := {first with first := first.first + n}
  let slots := fun i => if i = 0 then updated else ls.slot i
  if updated.first < first.stop then ⟨ls.count,slots⟩
  else ⟨ls.count-1,fun i => if i+1 < ls.count then slots (i+1) else slots i⟩

structure Source where
  id : UInt64
  generation : UInt32
  slot : UInt32
  appCode : UInt64
  rxMax : UInt64
  sent : UInt64
  txMax : Nat
  connSent : Nat
  connMax : Nat
  arena : Nat
  queue : StreamRead.Queue
  skip : Nat
  room : Nat
  idBound : id.toNat < 2^62
  codeBound : appCode.toNat < 2^62
  rxBound : rxMax.toNat < 2^62
  sentBound : sent.toNat < 2^62
  roomBound : room ≤ 1200

abbrev Packet := Nat → BitVec 8

structure State where
  flags : UInt64
  losses : Losses
  sent : Nat
  connSent : Nat
  gate : MayElicit.Input
  packet : Packet
  wire : List UInt8

def initial (q : Source) (flags : UInt64) (ls : Losses) (gate : MayElicit.Input) (packet : Packet) : State :=
  ⟨flags,ls,q.sent.toNat,q.connSent,gate,packet,[]⟩

def State.room (s : State) (q : Source) := q.room - s.wire.length

def State.has (s : State) (mask : UInt64) : Bool := (s.flags &&& mask) != 0
def State.clear (s : State) (mask : UInt64) := {s with flags := s.flags &&& (~~~mask)}

inductive Control where
  | reset | stop | credit
  deriving DecidableEq, Repr

namespace Control

def bit : Control → UInt64
  | .reset => 512
  | .stop => 1024
  | .credit => 4096

def kind : Control → BitVec 64
  | .reset => 7
  | .stop => 8
  | .credit => 4

def reserve : Control → Nat
  | .reset => 25
  | _ => 17

def encode (q : Source) : Control → List UInt8
  | .reset => [4] ++ Vput.encode q.id q.idBound ++ Vput.encode q.appCode q.codeBound ++
      Vput.encode q.sent q.sentBound
  | .stop => [5] ++ Vput.encode q.id q.idBound ++ Vput.encode q.appCode q.codeBound
  | .credit => [17] ++ Vput.encode q.id q.idBound ++ Vput.encode q.rxMax q.rxBound

end Control

def nextGate (g : MayElicit.Input) : MayElicit.Input :=
  {g with packetFlags := UInt64.ofBitVec (Elicit.mark g.packetFlags.toBitVec),
          referenceCount := g.referenceCount + 1}

def controlPacket (q : Source) (s : State) (c : Control) : Packet :=
  fun i => if 40 ≤ i ∧ i < 48 then
    AddRef.littleEndianByte (Elicit.mark s.gate.packetFlags.toBitVec) (i-40)
  else StreamRef.packetByte s.packet s.gate.referenceCount.toNat c.kind q.generation.toBitVec
    (q.slot.toBitVec.setWidth 64) i

def control (q : Source) (s : State) (c : Control) : State :=
  if !s.has c.bit then s
  else if c = .credit ∧ s.has 256 then s.clear c.bit
  else if c.reserve ≤ s.room q ∧ MayElicit.allowed {s.gate with needsReference := 1} then
    {s.clear c.bit with
      gate := nextGate s.gate
      packet := controlPacket q s c
      wire := s.wire ++ c.encode q}
  else s

def controls (q : Source) (s : State) :=
  control q (control q (control q s .reset) .stop) .credit

structure QueueView where
  metadata : Nat → StreamRead.Chunk
  payload : Nat → UInt8

def request (q : Source) (s : State) (offset n : Nat) (fin : Bool) : StreamFrame.Request :=
  ⟨q.id, UInt64.ofNat offset, fin, n, q.generation, q.slot, (q.skip + s.wire.length) % 8,
    s.room q, q.arena, q.queue, s.gate, q.idBound, Nat.le_trans (Nat.sub_le _ _) q.roomBound⟩

/-- Only a completed write consumes room and creates a recovery obligation.
    A deferred or rejected frame leaves the caller's prior progress intact. -/
def attempt (q : Source) (v : QueueView) (s : State) (offset n : Nat) (fin : Bool) :
    Option (State × StreamFrame.Plan) :=
  let r := request q s offset n fin
  match StreamFrame.reference r v.metadata v.payload with
  | .sent p bytes => some (⟨s.flags,s.losses,s.sent,s.connSent,nextGate s.gate,
      (StreamFrame.Result.sent p bytes).packet r s.packet,s.wire ++ bytes⟩,p)
  | _ => none

def allowance (q : Source) (s : State) :=
  min (min (q.queue.written - s.sent) (q.txMax - s.sent)) (q.connMax - s.connSent)

def wantFin (q : Source) (s : State) :=
  s.has 16 && !(s.has 32) && decide (s.sent + allowance q s = q.queue.written)

def fresh (q : Source) (v : QueueView) (s : State) : State :=
  if allowance q s = 0 ∧ wantFin q s = false then s
  else match attempt q v s s.sent (allowance q s) (wantFin q s) with
    | none => s
    | some (t,p) =>
      {t with
        sent := s.sent + p.count
        connSent := s.connSent + p.count
        flags := if p.fin then s.flags ||| 32 else s.flags}

def finish (q : Source) (v : QueueView) (s : State) : State :=
  if s.has 128 ∧ q.queue.written ≤ s.sent then
    match attempt q v s q.queue.written 0 true with
    | none => s
    | some (t,_) => fresh q v (t.clear 128)
  else fresh q v s

/-- Each complete retransmission removes the first range. A partial
    retransmission exhausts the room and leaves a shortened first range. -/
def resend (q : Source) (v : QueueView) (s : State) (remaining : Nat) : State :=
  if s.losses.count = 0 then finish q v s
  else match remaining with
    | 0 => s
    | fuel+1 =>
      let h := s.losses.slot 0
      match attempt q v s h.first (h.stop-h.first) false with
      | none => s
      | some (t,p) =>
        let u := {t with losses := s.losses.advance p.count}
        if h.first + p.count < h.stop then u else resend q v u fuel

def reference (q : Source) (v : QueueView) (flags : UInt64) (ls : Losses)
    (gate : MayElicit.Input) (packet : Packet) : State :=
  let s := controls q (initial q flags ls gate packet)
  if s.has 2048 then s else resend q v s ls.count

end Quic.StreamOut
