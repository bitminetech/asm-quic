import Reference.QuicSetLossTimer

namespace Quic.SetLossTimer.RFC9002

structure Inputs where
  recovery : Recovery
  received : Word
  transmitted : Word
  largestHandshakeAck : Word

def datagramSize : Nat := 1200

def amplificationBlocked (i : Inputs) : Prop :=
  i.recovery.role ≠ 0 ∧ i.recovery.flags.getLsbD 5 = false ∧
    3 * i.received.toNat < i.transmitted.toNat + datagramSize

instance (i : Inputs) : Decidable (amplificationBlocked i) := by
  unfold amplificationBlocked
  infer_instance

def peerCompletedValidation (i : Inputs) : Prop :=
  i.recovery.role ≠ 0 ∨ i.largestHandshakeAck ≠ unset ∨ i.recovery.confirmed = true

instance (i : Inputs) : Decidable (peerCompletedValidation i) := by
  unfold peerCompletedValidation
  infer_instance

def noFlight (r : Recovery) : Prop :=
  (r.space .initial).inFlight = 0 ∧ (r.space .handshake).inFlight = 0 ∧
    (r.space .application).inFlight = 0

instance (r : Recovery) : Decidable (noFlight r) := by
  unfold noFlight
  infer_instance

/-- RFC 9002 §6.2.1 in microseconds before machine-word representability. -/
def duration (r : Recovery) (space : Space) : Nat :=
  (r.smooth.toNat + max (4 * r.variance.toNat) Quic.PTOPeriod.granularity +
    (if space = .application then r.delay.toNat else 0)) * 2 ^ r.backoff.toNat

def probeDeadline (r : Recovery) (space : Space) (origin : Word) : Word :=
  deadline origin (duration r space)

def flightDeadline (r : Recovery) (space : Space) : Word :=
  let fields := r.space space
  if fields.inFlight = 0 ∨ (space = .application ∧ r.confirmed = false) then unset
  else probeDeadline r space fields.lastSent

def choose (i : Inputs) : Word :=
  let r := i.recovery
  let loss := earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)
  if loss ≠ unset ∨ 3 ≤ r.state.toNat then loss
  else if amplificationBlocked i then unset
  else if noFlight r then
    if peerCompletedValidation i then unset else probeDeadline r .initial r.now
  else earlier (flightDeadline r .application)
    (earlier (flightDeadline r .handshake) (flightDeadline r .initial))

def reference (i : Inputs) : Word × Word := (0, choose i)

end Quic.SetLossTimer.RFC9002
