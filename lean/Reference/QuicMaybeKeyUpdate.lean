import Reference.QuicKeyUpdate
import Reference.QuicPhaseStart

namespace Quic.MaybeKeyUpdate

abbrev Word := BitVec 64

structure Gate where
  state : Word
  flags : Word
  previousUntil : Word
  configured : Word
  sent : Word
  largest : Word
  first : Word

def threshold (configured : Word) : Word := if configured = 0 then 1000000 else configured

/-- The all-ones largest-acknowledged word means there has been no acknowledgement. -/
def due (g : Gate) : Prop :=
  g.state = 2 ∧ g.flags &&& 8 ≠ 0 ∧ g.previousUntil = -1 ∧
  (threshold g.configured).toNat ≤ g.sent.toNat ∧ g.largest ≠ -1 ∧ g.first.toNat ≤ g.largest.toNat

instance (g : Gate) : Decidable (due g) := by unfold due;infer_instance

structure Clock where
  nextPN : Word
  now : Word
  smooth : Word
  variance : Word
  maxDelay : Word
  count : Word

def clockUpdate (c : Clock) :=
  (Quic.PhaseStart.reference c.nextPN c.now c.smooth c.variance c.maxDelay c.count).2

structure Change where
  keys : Quic.KeyUpdate.Result
  timing : Quic.PhaseStart.Update

/-- A skipped update leaves all fields intact. Phase start records the next
    application packet number separately from the phase packet sentinel. -/
def reference (g : Gate) (c : Clock) (x : Quic.KeyUpdate.Input) : Option Change :=
  if due g then some ⟨Quic.KeyUpdate.reference x,clockUpdate c⟩ else none

end Quic.MaybeKeyUpdate
