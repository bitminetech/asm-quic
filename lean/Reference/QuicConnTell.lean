import Reference.QuicStreamTell

namespace Quic.ConnTell

abbrev Word := BitVec 64
open Quic.StreamTell.Notice (le)

/-- The list order is the connection's slot chain at entry. The next
    index is saved before a stream can release its own slot. -/
structure Stream where
  index : Nat
  handle : Word
  id : Word
  tag : Word
  code : Word
  acked : Word
  credit : StreamCredit.Credit
  finalSize : Word
  told : Word
  queue : List StreamTell.Segment

structure Request where
  extent : Nat
  reserve : Nat
  phase : Word
  role : Word
  connection : Word
  tag : Word
  socket : Word
  address : List UInt8
  key : List UInt8
  reason : Word
  error : Word
  windows : StreamCredit.Windows
  maxStreams : Nat

structure Cursor where
  count : Nat
  credit : StreamCredit.Credit
  peerDone : Nat
  peerMax : Nat
  deriving DecidableEq, Repr

def Cursor.flags (c : Cursor) := c.credit.flags

def Cursor.setFlags (c : Cursor) (f : Word) : Cursor :=
  {c with credit := {c.credit with flags := f}}

def room (q : Request) (c : Cursor) := Room.available q.extent c.count q.reserve

def connected (q : Request) : List UInt8 :=
  le 216 ++ le 3 ++ le q.connection ++ le q.tag ++ le (q.role ^^^ 1) ++ le q.socket ++
  q.address ++ le (BitVec.ofNat 64 q.key.length) ++ q.key ++ List.replicate (128 - q.key.length) 0

def closed (q : Request) (known : Bool) : List UInt8 :=
  le 48 ++ le (if known then 5 else 4) ++ le (if known then q.connection else 0) ++
  le q.tag ++ le q.reason ++ le q.error

def call (q : Request) (x : Stream) : StreamTell.Request :=
  ⟨q.extent,q.reserve,x.handle,q.connection,x.id,x.tag,x.code,x.acked,q.windows,q.maxStreams⟩

def prepare (c : Cursor) (x : Stream) : StreamTell.State :=
  ⟨c.count,⟨x.credit,x.finalSize,c.credit⟩,x.told,c.peerDone,c.peerMax,x.queue,[],[],false⟩

def advance (s : StreamTell.State) : Cursor :=
  ⟨s.count,s.credit.connection,s.peerDone,s.peerMax⟩

structure Report where
  cursor : Cursor
  bytes : List UInt8
  visits : List (Nat × StreamTell.State)

def visit (q : Request) (c : Cursor) : List Stream → Report
  | [] => ⟨c,[],[]⟩
  | x :: xs =>
    let out := StreamTell.reference (call q x) (prepare c x)
    let rest := visit q (advance out) xs
    ⟨rest.cursor,StreamTell.encoded (call q x) out ++ rest.bytes,(x.index,out) :: rest.visits⟩

inductive Plan where
  | idle
  | connect
  | streams
  | finish (known : Bool)
  | silent
  deriving DecidableEq, Repr

/-- Only active connections can send stream actions. A peer connection
    that never became known has no application-visible close event. -/
def plan (q : Request) (c : Cursor) : Plan :=
  if q.phase = 2 then
    if c.flags &&& 1 ≠ 0 then .streams
    else if c.flags &&& 2 ≠ 0 ∧ 216 ≤ room q c then .connect else .idle
  else if c.flags &&& 4 = 0 ∨ q.phase < 3 then .idle
  else if c.flags &&& 1 = 0 ∧ q.role ≠ 0 then .silent
  else if 48 ≤ room q c then .finish (c.flags &&& 1 != 0) else .idle

def announce (c : Cursor) : Cursor :=
  {(c.setFlags ((c.flags ||| 1) &&& ~~~2)) with count := c.count + 216}

def clearGone (c : Cursor) := c.setFlags (c.flags &&& ~~~4)

def applyPlan (q : Request) (c : Cursor) (xs : List Stream) : Plan → Report
  | .idle => ⟨c,[],[]⟩
  | .connect =>
    let out := visit q (announce c) xs
    {out with bytes := connected q ++ out.bytes}
  | .streams => visit q c xs
  | .finish known => ⟨{clearGone c with count := c.count + 48},closed q known,[]⟩
  | .silent => ⟨clearGone c,[],[]⟩

def reference (q : Request) (c : Cursor) (xs : List Stream) :=
  applyPlan q c xs (plan q c)

def status : Word := 0

end Quic.ConnTell
