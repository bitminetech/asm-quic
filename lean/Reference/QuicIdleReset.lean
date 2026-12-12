import Reference.QuicPTOPeriodUncapped

namespace Quic.IdleReset

abbrev Word := BitVec 64

structure Inputs where
  localUs : Word
  peerMs : Word
  clockUs : Word
  keepAliveMs : Word
  smoothUs : Word
  varianceUs : Word
  ackDelayUs : Word
  ptoCount : Word
  deriving DecidableEq

structure Timers where
  idleAt : Word
  pingAt : Word
  deriving DecidableEq

def disabled : Word := -1
def lastFinite : Nat := 2 ^ 64 - 2
def micros (milliseconds : Word) : Nat := milliseconds.toNat * 1000

/-- RFC 9000 §10.1 and §18.2. Zero means the endpoint omitted its timeout. -/
def effectiveIdle (localUs : Word) (peerMs : Word) : Nat :=
  if localUs = 0 then micros peerMs
  else if peerMs = 0 then localUs.toNat
  else min localUs.toNat (micros peerMs)

def deadline (now : Word) (wait : Nat) : Word :=
  BitVec.ofNat 64 (min lastFinite (now.toNat + wait))

/-- Application Data PTO uses the current backoff (RFC 9002 §6.2.1). -/
def idleDeadline (i : Inputs) : Word :=
  let idle := effectiveIdle i.localUs i.peerMs
  if idle = 0 then disabled
  else deadline i.clockUs (max idle
    (3 * PTOPeriodUncapped.duration 2 i.smoothUs i.varianceUs i.ackDelayUs i.ptoCount))

/-- The optional RFC 9000 §10.1.2 PING follows the configured quiet interval. -/
def pingDeadline (i : Inputs) : Word :=
  if i.keepAliveMs = 0 then disabled else deadline i.clockUs (micros i.keepAliveMs)

def reference (i : Inputs) : Word × Timers :=
  (0, ⟨idleDeadline i, pingDeadline i⟩)

end Quic.IdleReset
