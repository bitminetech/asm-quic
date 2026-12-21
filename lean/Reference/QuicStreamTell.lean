import Reference.QuicRoom
import Reference.QuicAction
import Reference.QuicStreamCredit
import Reference.QuicStreamHandle
import Reference.QuicConnHandle
import Reference.QuicStreamFree

namespace Quic.StreamTell

abbrev Word := BitVec 64

structure Segment where
  block : Nat
  offset : Nat
  data : List UInt8
  deriving Repr, DecidableEq

structure Request where
  extent : Nat
  reserve : Nat
  stream : Word
  connection : Word
  id : Word
  tag : Word
  code : Word
  acked : Word
  windows : StreamCredit.Windows
  maxStreams : Nat

inductive Notice where
  | opened (connection tag : Word)
  | data (bytes : List UInt8)
  | fin
  | reset (code : Word)
  | acked (count : Word)
  deriving Repr, DecidableEq

namespace Notice

def kind : Notice → Word
  | .opened .. => 6
  | .data .. => 7
  | .fin => 8
  | .reset .. => 9
  | .acked .. => 10

def size : Notice → Nat
  | .opened .. => 40
  | .data xs => 32 + (xs.length + 7) / 8 * 8
  | .fin => 24
  | .reset .. | .acked .. => 32

def le (x : Word) := (List.range 8).map fun i => UInt8.ofNat (x.toNat >>> (8*i))

def body : Notice → List UInt8
  | .opened c tag => le c ++ le tag
  | .data xs => le (BitVec.ofNat 64 xs.length) ++ xs ++
      List.replicate ((xs.length + 7) / 8 * 8 - xs.length) 0
  | .fin => []
  | .reset code => le code
  | .acked count => le count

def encode (stream : Word) (e : Notice) :=
  le (BitVec.ofNat 64 e.size) ++ le e.kind ++ le stream ++ e.body

end Notice

/-- The state tracks the new action suffix and the receive blocks returned
to the allocator, in release order. A final stream release owns both
remaining queues and unlinks the slot as specified by StreamFree.Result. -/
structure State where
  count : Nat
  credit : StreamCredit.State
  ackTold : Word
  peerDone : Nat
  peerMax : Nat
  queue : List Segment
  actions : List Notice := []
  released : List Nat := []
  freed : Bool := false

def room (q : Request) (s : State) := Room.available q.extent s.count q.reserve

def append (s : State) (e : Notice) :=
  {s with count := s.count + e.size, actions := s.actions ++ [e]}

def flags (s : State) := s.credit.stream.flags

def setFlags (s : State) (w : Word) :=
  {s with credit := {s.credit with stream := {s.credit.stream with flags := w}}}

def complete (f : Word) : Bool :=
  f &&& 64 != 0 && f &&& 256 != 0 && f &&& 24576 != 0 && f &&& 1544 == 0

def replenish (q : Request) (s : State) : State :=
  let done := s.peerDone + 1
  let limit := min (2^60) (q.maxStreams + done)
  let c := s.credit.connection
  if s.peerMax < limit then
    {s with
      peerDone := done, peerMax := limit
      credit := {s.credit with connection := {c with flags := c.flags ||| 256}}}
  else {s with peerDone := done}

def finish (q : Request) (s : State) : State :=
  let t := {s with credit := StreamCredit.reference q.windows s.credit}
  if complete (flags t) then
    let u := if flags t &&& 1 = 0 then replenish q t else t
    {u with freed := true}
  else t

def acknowledge (q : Request) (s : State) : State :=
  if q.acked = s.ackTold then finish q s
  else if room q s < 32 then s
  else finish q {(append s (.acked (q.acked - s.ackTold))) with ackTold := q.acked}

def reset (q : Request) (s : State) : State :=
  if flags s &&& 8 = 0 then acknowledge q s
  else if room q s < 32 then s
  else acknowledge q (setFlags (append s (.reset q.code)) ((flags s &&& ~~~8) ||| 16384))

/-- A peer reset accounts for its final offset without delivering a FIN. -/
def finalSize (q : Request) (s : State) : State :=
  if flags s &&& 24832 ≠ 0 ∨ s.credit.streamFinal ≠ s.credit.stream.consumed then reset q s
  else if room q s < 24 then s
  else reset q (setFlags (append s .fin) (flags s ||| 8448))

def takeData (s : State) (x : Segment) (n : Nat) : State :=
  let inc := BitVec.ofNat 64 n
  let a := s.credit.stream
  let b := s.credit.connection
  {append s (.data (x.data.take n)) with
    credit := {s.credit with
      stream := {a with consumed := a.consumed + inc}
      connection := {b with consumed := b.consumed + inc}}}

def retain (x : Segment) (n : Nat) : Segment :=
  {x with offset := x.offset + n, data := x.data.drop n}

/-- The last complete eight-byte unit can contain one to eight data bytes.
Stop at the first gap or when the action list cannot fit another unit. -/
def receive (q : Request) (s : State) : List Segment → State
  | [] => finalSize q s
  | x :: xs =>
    if x.offset ≠ s.credit.stream.consumed.toNat then finalSize q s
    else if room q s < 40 then s
    else
      let n := min x.data.length (room q s / 8 * 8 - 32)
      let t := takeData s x n
      if n < x.data.length then {t with queue := retain x n :: xs}
      else receive q {t with queue := xs, released := t.released ++ [x.block]} xs

def reference (q : Request) (s : State) : State :=
  if flags s &&& 2 = 0 then receive q s s.queue
  else if q.id = -1 ∧ flags s &&& 1 = 0 then s
  else if room q s < 40 then s
  else receive q (setFlags (append s (.opened q.connection q.tag)) (flags s &&& ~~~2)) s.queue

def encoded (q : Request) (s : State) := s.actions.flatMap (Notice.encode q.stream)

end Quic.StreamTell
