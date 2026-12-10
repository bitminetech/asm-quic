import Reference.QuicMayElicit

namespace Quic.MayElicit

abbrev Word := BitVec 64

/-- The operation cutpoint before the gate combines the nested call's result
    with the frame's storage and congestion tests. -/
def RingCutpoint (input : Input) (ring : Word) : Prop :=
  ring = (Quic.RingFree.available input.sentCount input.sentCapacity).toBitVec

def Expected (evaluate : Input → Word → Word) : Prop :=
  ∀ input ring, RingCutpoint input ring → evaluate input ring = (decisionWord input).toBitVec

end Quic.MayElicit
