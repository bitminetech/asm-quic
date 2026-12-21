import Std.Tactic.BVDecide
import Proofs.QuicStreamTellNotify

namespace Quic.StreamTell.Registered

def Late.bypass (q : Request) (s : State) : Late → Bool
  | .fin => decide (flags s &&& 24832 ≠ 0 ∨ s.credit.streamFinal ≠ s.credit.stream.consumed)
  | .reset => decide (flags s &&& 8 = 0)
  | .ack => decide (q.acked = s.ackTold)

theorem Late.bypassMask (q : Request) (s : State) (j : Late) :
    j.bypass q.mask s.mask = j.bypass q s := by cases j <;> rfl

theorem Late.resultMask (q : Request) (s : State) (j : Late) :
    (j.result q s).mask = j.result q.mask s.mask := by
  cases j <;> simp [Late.result,State.mask,Request.mask,append,setFlags,Late.notice,
    Late.value,Notice.mask,flags,Notice.size]

theorem finMask (w : Word) : w &&& 24832 = 0 ↔ w &&& 256 = 0 ∧ w &&& 24576 = 0 := by
  bv_decide

end Quic.StreamTell.Registered
