import Models.AsmCrypto.AES128CTRCommon
import Reference.AsmCrypto.SHA256

/-!
Shared memory, authority and trace predicates for the stateless crypto
baseline. Target statements use these definitions for functional correctness,
memory safety, ABI preservation, bounds, interference and confidentiality.
-/
namespace Crypto.Baseline

abbrev Memory := Address → BitVec 8

structure Trace where
  fetches : List Address
  reads : List Address
  writes : List Address
  stackPointers : List Address
  deriving DecidableEq

def PreservedOutside (before after : Memory) (output stack : Region) : Prop :=
  ∀ address, ¬output.Contains address → ¬stack.Contains address → after address = before address

/-- A scheduler/other-thread step preserves the bytes exclusively borrowed by
this call and its immutable code. It may change all other memory arbitrarily. -/
def Preserves (footprint : Address → Prop) (external : Nat → Memory → Memory) : Prop :=
  ∀ tick memory address, footprint address → external tick memory address = memory address

end Crypto.Baseline
