import Expected.QuicStreamTellReceiveChanges

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)

inductive Late where
  | fin | reset | ack

namespace Late

def size : Late → Nat
  | .fin => 24
  | _ => 32

def notice (q : Request) (s : State) : Late → Notice
  | .fin => .fin
  | .reset => .reset q.code
  | .ack => .acked (q.acked-s.ackTold)

def offset : Late → Nat
  | .ack => 344
  | _ => 48

def value (q : Request) (s : State) : Late → Address
  | .fin => flags s ||| 8448
  | .reset => (flags s &&& ~~~8) ||| 16384
  | .ack => q.acked

def result (q : Request) (s : State) (j : Late) :=
  let u := append s (j.notice q s)
  match j with
  | .ack => {u with ackTold := q.acked}
  | _ => setFlags u (j.value q s)

end Late

def Late.bypass (q : Request) (s : State) : Late → Bool
  | .fin => decide (flags s &&& 24832 ≠ 0 ∨ s.credit.streamFinal ≠ s.credit.stream.consumed)
  | .reset => decide (flags s &&& 8 = 0)
  | .ack => decide (q.acked = s.ackTold)

def notices : List Late := [.fin,.reset,.ack]

inductive NoticeChanges (l : StreamFree.Layout) (extent : Nat) (q : Request) :
    List Late → Bytes → State → Bytes → State → Bool → Prop where
  | done {m s} : NoticeChanges l extent q [] m s m s true
  | skip {f : Late} {fs m s dst out more} (absent : f.bypass q s = true)
      (tail : NoticeChanges l extent q fs m s dst out more) :
      NoticeChanges l extent q (f::fs) m s dst out more
  | short {f : Late} {fs m s} (needed : f.bypass q s ≠ true) (small : room q s < f.size) :
      NoticeChanges l extent q (f::fs) m s m s false
  | emit {f : Late} {fs m s mid dst out more} (needed : f.bypass q s ≠ true)
      (fits : f.size ≤ room q s)
      (effect : Matches extent mid (put m (l.stream+f.offset) (f.value q s)))
      (tail : NoticeChanges l extent q fs mid (f.result q s) dst out more) :
      NoticeChanges l extent q (f::fs) m s dst out more

end Quic.StreamTell.Registered
