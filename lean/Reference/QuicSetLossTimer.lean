import Reference.QuicPTOPeriod

namespace Quic.SetLossTimer

abbrev Word := BitVec 64

def unset : Word := 0xffffffffffffffff

def latest : Word := 0xfffffffffffffffe

inductive Space where
  | initial
  | handshake
  | application
  deriving DecidableEq

def Space.id : Space → Word
  | .initial => 0
  | .handshake => 1
  | .application => 2

structure SpaceRecovery where
  lossTime : Word
  inFlight : Word
  lastSent : Word

structure Recovery where
  space : Space → SpaceRecovery
  state : Word
  role : Word
  flags : Word
  now : Word
  smooth : Word
  variance : Word
  delay : Word
  backoff : Word

def Recovery.confirmed (r : Recovery) : Bool := r.flags.getLsbD 3

def earlier (a b : Word) : Word := if a.toNat < b.toNat then a else b

/-- Reserve NONE for an unarmed timer and saturate armed deadlines. -/
def deadline (origin : Word) (duration : Nat) : Word :=
  BitVec.ofNat 64 (min (origin.toNat + duration) latest.toNat)

def probeDeadline (r : Recovery) (space : Space) (origin : Word) : Word :=
  deadline origin (Quic.PTOPeriod.duration space.id r.smooth r.variance r.delay r.backoff)

def flightDeadline (r : Recovery) (space : Space) : Word :=
  let packetSpace := r.space space
  if packetSpace.inFlight = 0 ∨ (space = .application ∧ r.confirmed = false) then unset
  else probeDeadline r space packetSpace.lastSent

/-- RFC 9002 §6.2 and Appendix A.8 under the repository's connection policy.
Time-threshold loss takes precedence. Closing or later connections stop
scheduling PTO. The Initial PTO duration arms the client anti-deadlock probe
when the handshake is unconfirmed and there is no eligible in-flight probe. -/
def choose (r : Recovery) : Word :=
  let loss := earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)
  if loss ≠ unset ∨ 3 ≤ r.state.toNat then loss
  else
    let probe := earlier (flightDeadline r .application)
      (earlier (flightDeadline r .handshake) (flightDeadline r .initial))
    if probe = unset ∧ r.role = 0 ∧ r.confirmed = false then
      probeDeadline r .initial r.now
    else probe

def reference (r : Recovery) : Word × Word := (0, choose r)

end Quic.SetLossTimer
