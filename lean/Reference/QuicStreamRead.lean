import EthLib.Networking.Quic.Frame

namespace Quic.StreamRead

/-- The caller supplies the accessible extents independently of the queue bytes.
    All offsets are byte offsets. Arena offsets use zero as the null link. -/
structure Request where
  offset : Nat
  count : Nat
  destinationStart : Nat
  destinationExtent : Nat
  arenaExtent : Nat
  deriving DecidableEq, Repr

/-- The three public words of the stream record used by this operation. -/
structure Queue where
  head : Nat
  base : Nat
  written : Nat
  deriving DecidableEq, Repr

structure Chunk where
  next : Nat
  length : Nat
  deriving DecidableEq, Repr

structure Slice where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

inductive Result where
  | copied (bytes : List UInt8)
  | bufferTooSmall
  | invalidArgument
  deriving DecidableEq, Repr

def Result.status : Result → UInt64
  | .copied _ => 0
  | .bufferTooSmall => 1
  | .invalidArgument => 2

def streamLimit : Nat := 2 ^ 62

def chunkHeaderSize : Nat := 16

def destinationFits (r : Request) : Prop :=
  r.destinationStart + r.count ≤ r.destinationExtent

def queueFits (r : Request) (q : Queue) : Prop :=
  q.base ≤ r.offset ∧ r.offset + r.count ≤ q.written ∧
  q.written < streamLimit ∧ q.written - q.base ≤ r.arenaExtent

def headerFits (extent link : Nat) : Prop :=
  0 < link ∧ link % 8 = 0 ∧ link + chunkHeaderSize ≤ extent

def chunkFits (extent link remaining : Nat) (c : Chunk) : Prop :=
  0 < c.length ∧ c.length ≤ remaining ∧ link + chunkHeaderSize + c.length ≤ extent

instance (extent link : Nat) : Decidable (headerFits extent link) := by
  unfold headerFits
  infer_instance

instance (extent link remaining : Nat) (c : Chunk) :
    Decidable (chunkFits extent link remaining c) := by
  unfold chunkFits
  infer_instance

/-- The positive lengths must partition the queued stream interval. Each header
    and payload fits in the independently supplied arena extent. The remaining
    logical length bounds traversal even when an encoded link forms a cycle. -/
def slices (extent : Nat) (metadata : Nat → Chunk)
    (link remaining : Nat) : Option (List Slice) :=
  if link = 0 then
    if remaining = 0 then some [] else none
  else if headerFits extent link then
    let c := metadata link
    if h : chunkFits extent link remaining c then
      (slices extent metadata c.next (remaining - c.length)).map
        (fun rest => ⟨link + chunkHeaderSize, c.length⟩ :: rest)
    else none
  else none
termination_by remaining
decreasing_by
  change remaining - c.length < remaining
  have := h.1
  have := h.2.1
  omega

/-- RFC 9000 §19.8 addresses a slice of a logical stream. Concatenation here
    describes the representation of the retained interval, not a requirement
    to read the entire payload. An error result carries no usable bytes. -/
def reference (r : Request) (q : Queue) (metadata : Nat → Chunk)
    (payload : Nat → UInt8) : Result :=
  if r.destinationStart + r.count > r.destinationExtent then .bufferTooSmall
  else if r.count = 0 then .copied []
  else if q.base > r.offset ∨ r.offset + r.count > q.written ∨
      q.written ≥ streamLimit ∨ q.written - q.base > r.arenaExtent then .invalidArgument
  else
    match slices r.arenaExtent metadata q.head (q.written - q.base) with
    | none => .invalidArgument
    | some parts =>
      let contents := parts.flatMap fun s =>
        (List.range s.length).map fun i => payload (s.start + i)
      .copied ((contents.drop (r.offset - q.base)).take r.count)

/-- The transport queue is local to asm-quic. The wire-facing stream-data bound
    used by the queue is the pinned ETHLIB frame contract. -/
theorem ethlibStreamSpan (id offset : EthLib.Networking.Quic.Varint)
    (lengthPresent fin : Bool) (data : ByteArray) :
    (EthLib.Networking.Quic.Frame.Frame.stream id (some offset) lengthPresent fin data).Valid ↔
      offset.val + data.size < streamLimit := by
  rfl

end Quic.StreamRead
