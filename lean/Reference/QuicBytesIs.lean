import Reference.QuicEqual

namespace Quic.BytesIs

/-- Length-aware equality of the bounded ETHLIB byte spans. -/
def reference (memory : Equal.ByteMemory) (p q : Equal.Address) (n m : Nat) :
    BitVec 64 × BitVec 64 :=
  if n = m then Equal.reference memory p q n else (0, 0)

end Quic.BytesIs
