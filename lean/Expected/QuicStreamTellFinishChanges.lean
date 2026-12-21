import Expected.QuicStreamTellNoticeChanges

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

def afterCredit (q : Request) (s : State) :=
  {s with credit := StreamCredit.reference q.windows s.credit}

def willRelease (q : Request) (s : State) := complete (flags (afterCredit q s))

def beforeRelease (q : Request) (s : State) :=
  let u := afterCredit q s
  if willRelease q s && decide (flags u &&& 1 = 0) then replenish q u else u

/-- Exactly the four credit words and, on completion of a peer stream,
    its returned credit, maximum count and pending control flag. -/
def finishArena (l : StreamFree.Layout) (q : Request) (s : State) (m : Bytes) :=
  let u := afterCredit q s
  let a := put m (l.stream+336) u.credit.stream.advertised
  let b := put a (l.stream+48) u.credit.stream.flags
  let c := put b (l.conn+2128) u.credit.connection.advertised
  let d := put c (l.conn+72) u.credit.connection.flags
  if willRelease q s && decide (flags u &&& 1 = 0) then
    let done := u.peerDone + 1
    let limit := min (2^60) (q.maxStreams + done)
    let e := put d (l.conn+2176) (BitVec.ofNat 64 done)
    if u.peerMax < limit then
      put (put e (l.conn+2168) (BitVec.ofNat 64 limit)) (l.conn+72) (u.credit.connection.flags ||| 256)
    else e
  else d

end Quic.StreamTell.Registered
