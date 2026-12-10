namespace Quic.Space

/-- Recovery selects one of the three packet number spaces in RFC 9002 §4.1
and Appendix A.2. The connection layout stores them in this order. -/
inductive PacketNumberSpace where
  | initial
  | handshake
  | applicationData
  deriving DecidableEq, Repr

def PacketNumberSpace.index : PacketNumberSpace → Nat
  | .initial => 0
  | .handshake => 1
  | .applicationData => 2

/-- The connection layout in include/state.inc places three contiguous space
records at byte 344 with a stride of 496 bytes. -/
def offset (space : PacketNumberSpace) : Nat :=
  344 + 496 * space.index

end Quic.Space
