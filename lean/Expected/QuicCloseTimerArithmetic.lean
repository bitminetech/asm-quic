import Reference.QuicPTOPeriodUncapped
import Reference.QuicCloseTimer

namespace Quic.CloseTimer

def checkedAdd (a b : Word) : Option Word :=
  let sum := a + b
  if sum.toNat < b.toNat then none else some sum

def checkedDeadline (now : Word) (pto : Option Word) : Word :=
  let limit := BitVec.ofNat 64 lastFinite
  match pto >>= fun p => checkedAdd now p >>= (checkedAdd · p) >>= (checkedAdd · p) with
  | none => limit
  | some d => if d = -1 then limit else d

def ArithmeticExpected : Prop :=
  ∀ now smooth variance maxDelay : Word,
    checkedDeadline now (PTOPeriodUncapped.period 2 smooth variance maxDelay 0).2 =
      deadline now smooth variance maxDelay

end Quic.CloseTimer
