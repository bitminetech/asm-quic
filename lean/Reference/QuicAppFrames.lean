import Reference.QuicStreamOut

namespace Quic.AppFrames

/-- The five pending application controls, in transmission order. -/
inductive Control where
  | done | response | retire | data | streams
  deriving DecidableEq, Repr

structure Request where
  skip : Nat
  room : Nat
  challenge : UInt64
  sequence : UInt64
  rxMax : UInt64
  peerMax : UInt64
  connMax : Nat
  arena : Nat
  roomBound : room ≤ 1200
  seqBound : sequence.toNat < 2^62
  rxBound : rxMax.toNat < 2^62
  peerBound : peerMax.toNat < 2^62

/-- Every assigned slot supplies its own queue and stream parameters.
    The packet cursor and connection counters are shared by the whole list. -/
structure Stream where
  source : StreamOut.Source
  view : StreamOut.QueueView
  flags : UInt64
  losses : StreamOut.Losses

inductive Entry where
  | unassigned (index : UInt32)
  | assigned (stream : Stream)

def Entry.index : Entry → UInt32
  | .unassigned i => i
  | .assigned stream => stream.source.slot

structure Update where
  flags : UInt64
  losses : StreamOut.Losses
  sent : Nat

structure State where
  flags : UInt64
  pending : Bool
  connSent : Nat
  gate : MayElicit.Input
  packet : StreamOut.Packet
  wire : List UInt8
  changed : UInt32 → Option Update

def initial (flags : UInt64) (pending : Bool) (sent : Nat) (g : MayElicit.Input)
    (packet : StreamOut.Packet) : State := ⟨flags,pending,sent,g,packet,[],fun _ => none⟩

def State.room (s : State) (q : Request) := q.room - s.wire.length
def State.retirement (s : State) (q : Request) : UInt64 :=
  if s.pending then q.sequence else 0xffffffffffffffff

namespace Control

def mask : Control → UInt64
  | .done => 64
  | .response => 16384
  | .retire => 0
  | .data => 128
  | .streams => 256

def requested (s : State) (c : Control) : Bool :=
  if c = .retire then s.pending else (s.flags &&& c.mask) != 0

def reserve (c : Control) : Nat := if c = .done then 1 else 9

def kind : Control → BitVec 64
  | .done => 6
  | .response => 0
  | .retire => 9
  | .data => 3
  | .streams => 5

def need (c : Control) : UInt64 := if c = .response then 0 else 1

def encode (q : Request) : Control → List UInt8
  | .done => [30]
  | .response => 27 :: List.ofFn (fun i : Fin 8 =>
      UInt8.ofBitVec (AddRef.littleEndianByte q.challenge.toBitVec i.val))
  | .retire => 25 :: Vput.encode q.sequence q.seqBound
  | .data => 16 :: Vput.encode q.rxMax q.rxBound
  | .streams => 18 :: Vput.encode q.peerMax q.peerBound

/-- RETIRE_CONNECTION_ID uses the complete second word of the frame
    reference so a loss can requeue any legal sequence number. -/
def record (q : Request) (c : Control) : AddRef.FrameRef :=
  AddRef.pack c.kind 0 0 0 (if c = .retire then q.sequence.toBitVec else 0)

def packet (q : Request) (s : State) (c : Control) : StreamOut.Packet :=
  fun i => if 40 ≤ i ∧ i < 48 then
    AddRef.littleEndianByte (Elicit.mark s.gate.packetFlags.toBitVec) (i-40)
  else if c = .response then s.packet i
  else AddRef.append s.packet s.gate.referenceCount.toNat (c.record q) i

def gate (s : State) (c : Control) : MayElicit.Input :=
  if c = .response then
    {s.gate with packetFlags := UInt64.ofBitVec (Elicit.mark s.gate.packetFlags.toBitVec)}
  else StreamOut.nextGate s.gate

end Control

def control (q : Request) (s : State) (c : Control) : State :=
  if c.requested s ∧ c.reserve ≤ s.room q ∧ MayElicit.allowed {s.gate with needsReference := c.need} then
    {s with flags := s.flags &&& (~~~c.mask)
            pending := if c = .retire then false else s.pending
            gate := c.gate s
            packet := c.packet q s
            wire := s.wire ++ c.encode q}
  else s

def controls (q : Request) (s : State) : State :=
  [Control.done,.response,.retire,.data,.streams].foldl (control q) s

def source (q : Request) (s : State) (st : Stream) : StreamOut.Source :=
  {st.source with connSent := s.connSent, connMax := q.connMax, arena := q.arena,
                  skip := (q.skip + s.wire.length) % 8, room := s.room q,
                  roomBound := Nat.le_trans (Nat.sub_le _ _) q.roomBound}

def runStream (q : Request) (s : State) (st : Stream) : StreamOut.State :=
  StreamOut.reference (source q s st) st.view st.flags st.losses s.gate s.packet

def visit (q : Request) (s : State) : Entry → State
  | .unassigned _ => s
  | .assigned st =>
    let t := runStream q s st
    {s with connSent := t.connSent, gate := t.gate, packet := t.packet,
            wire := s.wire ++ t.wire,
            changed := fun i => if i = st.source.slot then some ⟨t.flags,t.losses,t.sent⟩ else s.changed i}

/-- Traverse the connection's finite chain in its original order. Each
    assigned stream sees all charges and bytes from earlier streams. -/
def reference (q : Request) (entries : List Entry) (flags : UInt64) (pending : Bool)
    (sent : Nat) (gate : MayElicit.Input) (packet : StreamOut.Packet) : State :=
  entries.foldl (visit q) (controls q (initial flags pending sent gate packet))

end Quic.AppFrames
