import Reference.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002

def lossMinimum (r : Recovery) : Word :=
  earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)

def probeMinimum (r : Recovery) : Word :=
  earlier (flightDeadline r .application)
    (earlier (flightDeadline r .handshake) (flightDeadline r .initial))

/-- The post-scan check sees the running minimum and therefore only needs to
check Application flight explicitly. Unconfirmed Application flight does
not contribute its own deadline and cannot trigger an anti-deadlock probe. -/
def scanSelection (i : Inputs) : Word :=
  let r := i.recovery
  let loss := lossMinimum r
  let probe := probeMinimum r
  if loss ≠ unset ∨ 3 ≤ r.state.toNat then loss
  else if amplificationBlocked i then unset
  else if probe = unset ∧ (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i then
    probeDeadline r .initial r.now
  else probe

def SelectionExpected : Prop :=
  ∀ i, scanSelection i = choose i

end Quic.SetLossTimer.RFC9002
