import Expected.QuicFrameAckFields
import Reference.QuicOnAck

namespace Quic.FrameAck

def Range.receipt (r : Range) : OnAck.Range := ⟨r.smallest,r.largest⟩

def ValidRange (nextPN : Nat) (r : Range) :=
  r.smallest ≤ r.largest ∧ r.largest < nextPN ∧ r.largest < 2^62

def Separated (r s : Range) := s.largest + 2 ≤ r.smallest

structure Delivered (size nextPN space used : Nat) (q : Request) : Prop where
  cursor : used ≤ size
  minimum : 2*q.ranges.length + 2 ≤ used
  nonempty : 0 < q.ranges.length
  capacity : q.ranges.length ≤ Expected.capacity
  spaceEq : q.space = space
  delay : q.delay < 2^64
  valid : ∀ r ∈ q.ranges, ValidRange nextPN r
  sorted : q.ranges.Pairwise Separated

def Bounded (size nextPN space : Nat) : Outcome → Prop
  | .truncated => True
  | .frameEncoding used | .protocolViolation used => used ≤ size
  | .ack used q => Delivered size nextPN space used q

end Quic.FrameAck
