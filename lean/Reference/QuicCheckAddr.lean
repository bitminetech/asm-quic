import Init

namespace Quic.CheckAddr

/-- The portable Address layout stores the family and UDP port as unsigned
64-bit values. Validation of these fields does not depend on the IP bytes. -/
def valid (family port : Nat) : Prop :=
  (family = 4 ∨ family = 6) ∧ port < 65536

instance (family port : Nat) : Decidable (valid family port) :=
  inferInstanceAs (Decidable ((family = 4 ∨ family = 6) ∧ port < 65536))

def word (family port : BitVec 64) : BitVec 64 :=
  if valid family.toNat port.toNat then 1 else 0

end Quic.CheckAddr
