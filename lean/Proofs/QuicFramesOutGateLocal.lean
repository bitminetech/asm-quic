import Proofs.QuicFramesOutGateProtect
import Proofs.QuicFramesOutGateContext

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {w : Address}
    {slots : List (Nat × Address)} {i : Nat}

def decision (gate : MayElicit.Input) (c : GateUse) :=
  (MayElicit.decisionWord {gate with needsReference := c.need}).toBitVec

theorem decision_eq (gate : MayElicit.Input) (c : GateUse) :
    decision gate c = if MayElicit.allowed {gate with needsReference := c.need} then 1 else 0 := by
  unfold decision MayElicit.decisionWord
  split <;> rfl

theorem Installed.lastWord (bank : Installed p b m t slots) (g : Geometry p b)
    (fresh : ∀ d ∈ slots.map Prod.fst, bodyStart p + 64 ≤ d ∨ d+8 ≤ bodyStart p + 56)
    (store : u = written t (localPtr p b 56) w) :
    Installed p b m u slots ∧ wordAt u (localPtr p b 56) = w := by
  have push := bank.push (i := bodyStart p+56) (w := w) g
    (by cases p <;> decide) (by cases p <;> decide) fresh store
  exact ⟨push.drop,push.value _ _ (.head _)⟩

end Quic.FramesOut.Registered
