import Reference.QuicZero
import Proofs.Baseline

namespace Quic.Zero

def Inside (base : Address) (length : Nat) (p : Address) : Prop :=
  base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + length

instance (base : Address) (length : Nat) (p : Address) : Decidable (Inside base length p) :=
  inferInstanceAs (Decidable (base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + length))

/-- The requested span contains only zero. Every other byte agrees with entry. -/
def Zeroed (before after : ByteMemory) (dst : Address) (count : Nat) : Prop :=
  ∀ p, after p = if Inside dst count p then 0 else before p

def ReferenceExpected : Prop :=
  ∀ before after dst count,
    dst.toNat + count ≤ 2^64 →
    Zeroed before after dst count →
    let result := reference count
    result.1 = 0 ∧ result.2.size = count ∧
    ∀ i, ∀ h : i < result.2.size,
      (result.2[i]'h).toBitVec = after (address dst i)

end Quic.Zero
