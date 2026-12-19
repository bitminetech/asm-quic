import EthLib.Networking.Quic.Frame

namespace Quic.AckFrame
open EthLib.Networking.Quic

/-- Inclusive packet numbers, largest range first in the space record. -/
structure Interval where
  low : Varint
  high : Varint

def Descending : Varint → List Interval → Prop
  | _, [] => True
  | prev, r :: rs => r.low.val ≤ r.high.val ∧ r.high.val + 2 ≤ prev.val ∧ Descending r.low rs

structure Input where
  start : Nat
  now : Nat
  space : Nat
  received : Nat
  first : Interval
  rest : List Interval

structure Valid (x : Input) : Prop where
  offset : x.start ≤ 1184
  clock : x.now < 2^64
  id : x.space ≤ 2
  arrival : x.received < 2^64
  first : x.first.low.val ≤ x.first.high.val
  count : x.rest.length ≤ 11
  order : Descending x.first.low x.rest

def room (x : Input) := 1184 - x.start

def selected (x : Input) := x.rest.take ((room x - 32) / 16)

/-- The node uses an ACK delay exponent of three in Application space. -/
def delay (x : Input) : Varint :=
  ⟨if x.space = 2 then min ((x.now - x.received) / 8) 1073741823 else 0, by
    split <;> omega⟩

def span (r : Interval) : Varint :=
  ⟨r.high.val - r.low.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.high.isLt⟩

def gap (prev : Varint) (r : Interval) : Varint :=
  ⟨prev.val - r.high.val - 2, by have := prev.isLt; omega⟩

def additional : Varint → List Interval → List Frame.AckRange
  | _, [] => []
  | prev, r :: rs => (gap prev r, span r) :: additional r.low rs

def fields (x : Input) : Frame.Ack :=
  ⟨x.first.high, delay x, span x.first, additional x.first.low (selected x), none⟩

/-- The caller reserves the authentication tag beyond the fixed packet prefix.
    Empty output means deferral. ETHLIB validates and encodes all ACK fields. -/
def reference (x : Input) :=
  if room x < 40 then .ok [] else Frame.encodeList (.ack (fields x))

end Quic.AckFrame
