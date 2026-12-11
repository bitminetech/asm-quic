import Reference.QuicCopy
import Proofs.Baseline

namespace Quic.Copy

def Inside (base : Address) (length : Nat) (p : Address) : Prop :=
  base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + length

instance (base : Address) (length : Nat) (p : Address) : Decidable (Inside base length p) :=
  inferInstanceAs (Decidable (base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + length))

/-- The written span contains the entry snapshot. Other bytes agree with entry. -/
def Copied (before after : ByteMemory) (dst src : Address) (count : Nat) : Prop :=
  ∀ p, after p =
    if Inside dst count p then before (address src (p.toNat - dst.toNat))
    else before p

def ReferenceExpected : Prop :=
  ∀ before after dst src extent count (room : count ≤ extent),
    dst.toNat + count ≤ 2^64 →
    Copied before after dst src count →
    let result := reference before src extent count room
    result.1 = 0 ∧ result.2.size = count ∧
    ∀ i, ∀ h : i < result.2.size,
      (result.2[i]'h).toBitVec = after (address dst i)

def Separated (dst src : Address) (count : Nat) : Prop :=
  ∀ p, Inside dst count p → ¬ Inside src count p

/-- Caller-local forward moves may overlap. Future source bytes are intact
    after each completed prefix. Independent arguments use `Separated`. -/
def ForwardSafe (dst src : Address) (count : Nat) : Prop :=
  dst.toNat < src.toNat ∨ Separated dst src count

end Quic.Copy
