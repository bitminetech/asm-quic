import Proofs.QuicStreamTellNotify

namespace Quic.StreamTell.Registered

theorem Late.bypassMask (q : Request) (s : State) (j : Late) :
    j.bypass q.mask s.mask = j.bypass q s := by cases j <;> rfl

theorem Late.resultMask (q : Request) (s : State) (j : Late) :
    (j.result q s).mask = j.result q.mask s.mask := by
  cases j <;> simp [Late.result,State.mask,Request.mask,append,setFlags,Late.notice,
    Late.value,Notice.mask,flags,Notice.size]

theorem finMask (w : Word) : w &&& 24832 = 0 ↔ w &&& 256 = 0 ∧ w &&& 24576 = 0 := by
  rw [show (24832 : Word) = 256 ||| 24576 from rfl,BitVec.and_or_distrib_left]
  exact BitVec.or_eq_zero_iff

end Quic.StreamTell.Registered
