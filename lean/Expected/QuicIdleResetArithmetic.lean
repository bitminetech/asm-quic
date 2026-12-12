import Reference.QuicIdleReset

namespace Quic.IdleReset

def wordMax : Nat := 2 ^ 64 - 1
def maxMilliseconds : Nat := wordMax / 1000
def finite : Word := BitVec.ofNat 64 lastFinite

def saturatedMicros (ms : Word) : Word :=
  if maxMilliseconds < ms.toNat then disabled else ms * 1000

def smallerNonzero (a b : Word) : Word :=
  if a = 0 then b else if b = 0 ∨ a.toNat < b.toNat then a else b

def idleWait (localUs peerMs : Word) : Word :=
  smallerNonzero localUs (saturatedMicros peerMs)

def checkedAdd (a b : Word) : Option Word :=
  if (a + b).toNat < b.toNat then none else some (a + b)

def reserveDisabled (sum : Option Word) : Word :=
  match sum with
  | none => finite
  | some d => if d = disabled then finite else d

def checkedIdle (now idle : Word) (pto : Option Word) : Word :=
  if idle = 0 then disabled else
    reserveDisabled (do
      let p ← pto
      let double ← checkedAdd p p
      let triple ← checkedAdd double p
      let period := if triple.toNat < idle.toNat then idle else triple
      checkedAdd period now)

def checkedPing (now ms : Word) : Word :=
  if ms = 0 then disabled
  else if maxMilliseconds < ms.toNat then finite
  else reserveDisabled (checkedAdd (ms * 1000) now)

def ArithmeticExpected : Prop :=
  ∀ i : Inputs,
    checkedIdle i.clockUs (idleWait i.localUs i.peerMs)
      (PTOPeriodUncapped.period 2 i.smoothUs i.varianceUs i.ackDelayUs i.ptoCount).2 =
      idleDeadline i ∧
    checkedPing i.clockUs i.keepAliveMs = pingDeadline i

end Quic.IdleReset
