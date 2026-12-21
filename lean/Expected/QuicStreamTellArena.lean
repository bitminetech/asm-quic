import Expected.QuicStreamTellAfterChanges

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

def ArenaEffect (b : Buffers) (tx : List Nat) (q : Request) (s : State) (m dst : Bytes) :=
  if flags s &&& 2 = 0 then FlowChanges b tx q s m dst
  else if (q.id = -1 ∧ flags s &&& 1 = 0) ∨ room q s < 40 then dst = m
  else ∃ mid, Matches b.extent mid (put m (b.layout.stream+48) (flags s &&& ~~~2)) ∧
    FlowChanges b tx q (setFlags (append s (.opened q.connection q.tag)) (flags s &&& ~~~2)) mid dst

def executionBudget (b : Buffers) (tx : List Nat) (xs : List Segment) :=
  883 + 40*b.layout.prior.length + 2424*tx.length + 5014*xs.length +
    8*(xs.flatMap Segment.data).length

end Quic.StreamTell.Registered
