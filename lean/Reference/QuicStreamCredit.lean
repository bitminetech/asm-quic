import EthLib.Networking.Quic.Varint

namespace Quic.StreamCredit

abbrev Word := BitVec 64

/-- Maximum offset carried in an RFC 9000 MAX_DATA or MAX_STREAM_DATA frame. -/
def maxOffset : Nat := EthLib.Networking.Quic.Varint.capacity 3 - 1

abbrev noFinal : Word := -1
abbrev receiveDone : Word := 256
abbrev maxStreamData : Word := 4096
abbrev maxData : Word := 128

structure Credit where
  consumed : Word
  advertised : Word
  flags : Word
  deriving Repr, DecidableEq

structure State where
  stream : Credit
  streamFinal : Word
  connection : Credit
  deriving Repr, DecidableEq

structure Windows where
  stream : Word
  connection : Word
  deriving Repr, DecidableEq

/-- RFC 9000 §§4.1–4.2 leave the update policy to the receiver. The local
policy replenishes a window when at least half is consumed. Comparing twice
the outstanding credit implements the threshold for both even and odd
windows. At the largest representable offset there is no further increase. -/
def replenish (w : Word) (flag : Word) (s : Credit) : Credit :=
  let proposed := min maxOffset (s.consumed.toNat + w.toNat)
  if 2 * (s.advertised.toNat - s.consumed.toNat) ≤ w.toNat ∧ s.advertised.toNat < proposed then
    { s with advertised := BitVec.ofNat 64 proposed, flags := s.flags ||| flag }
  else s

def streamOpen (s : State) : Prop := s.stream.flags &&& receiveDone = 0 ∧ s.streamFinal = noFinal

instance (s : State) : Decidable (streamOpen s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def reference (w : Windows) (s : State) : State :=
  { s with
    stream := if streamOpen s then replenish w.stream maxStreamData s.stream else s.stream
    connection := replenish w.connection maxData s.connection }

end Quic.StreamCredit
