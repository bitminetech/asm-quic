import Reference.QuicEqual

namespace Quic.Equal

/-- Each byte difference contributes all its bits to the reduction. -/
def reduce (acc : BitVec 64) (a b : BitVec 8) : BitVec 64 :=
  acc ||| (a ^^^ b).zeroExtend 64

def matched (memory : ByteMemory) (a b : Address) (count : Nat) : Prop :=
  ∀ i, i < count → memory (address a i) = memory (address b i)

def ReductionExpected : Prop :=
  ∀ acc a b, reduce acc a b = 0 ↔ acc = 0 ∧ a = b

def ReferenceExpected : Prop :=
  ∀ memory a b count, (reference memory a b count).1 = 0 ∧
    ((reference memory a b count).2 = 1 ↔ matched memory a b count) ∧
    ((reference memory a b count).2 = 0 ↔ ¬ matched memory a b count)

end Quic.Equal
