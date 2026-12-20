import Reference.QuicAddRef
import Reference.QuicElicit
import Reference.QuicMayElicit
import Reference.QuicStreamRead
import Reference.QuicVput
import Reference.QuicVput2

namespace Quic.StreamFrame

/-- The output range begins at the packet cursor. The stream reader
    borrows an aligned view of the payload, including its leading skip. -/
structure Request where
  id : UInt64
  offset : UInt64
  fin : Bool
  count : Nat
  generation : UInt32
  slot : UInt32
  start : Nat
  room : Nat
  arena : Nat
  queue : StreamRead.Queue
  gate : MayElicit.Input
  idBound : id.toNat < 2^62
  roomBound : room ≤ 1200

def admitted (q : Request) := MayElicit.allowed {q.gate with needsReference := 1}

/-- A sent packet stores the offset and length in a single word. -/
def representable (q : Request) := q.offset.toNat < 2^48

instance (q : Request) : Decidable (representable q) := by
  unfold representable
  infer_instance

def overhead (q : Request) (fit : representable q) :=
  3 + Vlen.width q.id q.idBound + Vlen.width q.offset (by unfold representable at fit;omega)

structure Plan where
  count : Nat
  fin : Bool
  short : count < 16384

def plan (q : Request) (fit : representable q) : Plan :=
  let n := min q.count (q.room - overhead q fit)
  ⟨n,q.fin && decide (n = q.count),by have := q.roomBound; unfold n;omega⟩

def header (q : Request) (fit : representable q) (p : Plan) : List UInt8 :=
  [(if p.fin then 15 else 14)] ++ Vput.encode q.id q.idBound ++
    Vput.encode q.offset (by unfold representable at fit;omega) ++
    Vput2.encode (UInt64.ofNat p.count) (by have := p.short;change p.count % 2^64 < 16384;omega)

def readRequest (q : Request) (fit : representable q) (p : Plan) : StreamRead.Request :=
  let skip := (q.start + overhead q fit) % 8
  ⟨q.offset.toNat,p.count,skip,skip + (q.room - overhead q fit),q.arena⟩

def recovery (q : Request) (p : Plan) : AddRef.FrameRef :=
  ⟨2,if p.fin then 1 else 0,q.generation.toBitVec.setWidth 16,q.slot.toBitVec,
    q.offset.toBitVec ||| (BitVec.ofNat 64 p.count <<< 48)⟩

inductive Result where
  | deferred
  | tooSmall
  | invalid
  | sent (p : Plan) (wire : List UInt8)

def Result.status : Result → Nat
  | .tooSmall => 1
  | .invalid => 2
  | _ => 0

def Result.report : Result → Nat × Nat
  | .sent p wire => (p.count,wire.length)
  | _ => (0,0)

def Result.packet (q : Request) (before : Nat → BitVec 8) : Result → Nat → BitVec 8
  | .sent p _ => fun i =>
    if 40 ≤ i ∧ i < 48 then AddRef.littleEndianByte (Elicit.mark q.gate.packetFlags.toBitVec) (i-40)
    else AddRef.append before q.gate.referenceCount.toNat (recovery q p) i
  | _ => before

/-- Admission denial and an empty non-FIN request are ordinary no-ops.
    An exact header-sized range suffices for a FIN with no payload. -/
def reference (q : Request) (metadata : Nat → StreamRead.Chunk) (payload : Nat → UInt8) : Result :=
  if !admitted q then .deferred
  else if h : representable q then
    if q.count = 0 ∧ !q.fin then .deferred
    else if q.room < overhead q h ∨ (q.room = overhead q h ∧ 0 < q.count) then .tooSmall
    else
      let p := plan q h
      match StreamRead.reference (readRequest q h p) q.queue metadata payload with
      | .copied bytes => .sent p (header q h p ++ bytes)
      | _ => .invalid
  else .invalid

end Quic.StreamFrame
