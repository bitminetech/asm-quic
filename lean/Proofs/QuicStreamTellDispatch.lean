import Expected.QuicStreamTellNoticeChanges

namespace Quic.StreamTell.Registered

def dispatch (q : Request) : List Late → State → State
  | [], s => finish q s
  | f::fs, s =>
      if f.bypass q s then dispatch q fs s
      else if room q s < f.size then s
      else dispatch q fs (f.result q s)

theorem NoticeChanges.run {l extent q fs m s dst out more}
    (h : NoticeChanges l extent q fs m s dst out more) :
    dispatch q fs s = if more then finish q out else out := by
  induction h with
  | done => rfl
  | skip absent _ ih => rw [dispatch,if_pos absent,ih]
  | short needed small => rw [dispatch,if_neg needed,if_pos small];rfl
  | emit needed fits _ _ ih => rw [dispatch,if_neg needed,if_neg (Nat.not_lt.mpr fits),ih]

theorem dispatchRef (q : Request) (s : State) : dispatch q notices s = finalSize q s := by
  have ack (u : State) : dispatch q [.ack] u = acknowledge q u := by
    simp only [dispatch,Late.bypass,decide_eq_true_eq,acknowledge]
    rfl
  have rst (u : State) : dispatch q [.reset,.ack] u = reset q u := by
    rw [dispatch,ack,ack]
    simp only [Late.bypass,decide_eq_true_eq,reset]
    rfl
  rw [notices,dispatch,rst,rst]
  simp only [Late.bypass,decide_eq_true_eq,finalSize]
  rfl

theorem NoticeChanges.result {l extent q m s dst out more}
    (h : NoticeChanges l extent q notices m s dst out more) :
    finalSize q s = if more then finish q out else out := by
  rw [← dispatchRef,h.run]

end Quic.StreamTell.Registered
