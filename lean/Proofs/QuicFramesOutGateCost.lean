import Proofs.QuicFramesOutGateWords
import Proofs.QuicFramesOutGateLocal

namespace Quic.FramesOut.Registered
open MayElicit.Contract

def gateCharge {α : Type} (charge : α → Nat) : Sum Observations α → Nat :=
  Sum.elim List.length charge

theorem costGate {α : Type} (charge : α → Nat) (log : Observations) :
    cost (gateCharge charge) [.nested .admission (.inl log)] = log.length :=
  Nat.add_zero _

end Quic.FramesOut.Registered
