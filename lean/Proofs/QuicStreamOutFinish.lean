import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutLiveWords

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)

variable {b : Buffers} {q q' : State} {job : Transfer} {orig : Bytes}
    {x y : StreamFrame.Result}

theorem sameAfterFrame (states : Same q q')
    (agree : StreamFrame.SameOutput (request b.q q job.offset job.count job.fin) x y) :
    Same (afterFrame b q job x) (afterFrame b q' job y) := by
  refine ⟨states.flags,states.losses,states.sent,states.conn,?_,?_,?_⟩
  · cases agree <;> simp only [afterFrame,afterGate,states.gate]
  · intro i hi
    cases agree <;> simp only [afterFrame,← states.request_eq b.q,StreamFrame.Result.packet,
      AddRef.append,states.packet i hi]
  · have len : (emitted x).length = (emitted y).length := by
      cases agree with
      | sent _ _ _ left right => simp only [emitted,List.length_append,left,right]
      | _ => rfl
    simp only [afterFrame,List.length_append,len,states.length]

/-- The only alternatives after the FIN check are to attempt new data
    from the resulting stream state or to return the bytes already sent. -/
inductive FinNext where
  | more (q : State)
  | done (q : State)

def FinNext.result (b : Buffers) (orig : Bytes) : FinNext → State
  | .more s => fresh b.q (originalView b orig) s
  | .done s => s

def postRetry (b : Buffers) (q : State) (ans : StreamFrame.Result) : FinNext :=
  if reply ans = .sent then
    .more ((afterFrame b q (retryFin b) ans).clear 128)
  else .done q

def finNext (b : Buffers) (orig : Bytes) (q : State) :=
  if q.has 128 ∧ b.q.queue.written ≤ q.sent then
    postRetry b q (frameResult b orig q (retryFin b))
  else .more q

theorem finishFrom (b : Buffers) (orig : Bytes) (q : State) :
    finish b.q (originalView b orig) q = (finNext b orig q).result b orig := by
  unfold finish finNext
  split
  · have eq := attemptFrame b orig q (retryFin b)
    change attempt b.q (originalView b orig) q b.q.queue.written 0 true = _ at eq
    rw [eq]
    cases frameResult b orig q (retryFin b) <;> rfl
  · rfl

inductive FinNext.SameNext : FinNext → FinNext → Prop where
  | more {q q' : State} (states : Same q q') : SameNext (.more q) (.more q')
  | done {q q' : State} (states : Same q q') : SameNext (.done q) (.done q')

theorem samePostRetry (states : Same q q')
    (agree : StreamFrame.SameOutput (request b.q q (retryFin b).offset 0 true) x y) :
    FinNext.SameNext (postRetry b q x) (postRetry b q' y) := by
  unfold postRetry
  rw [sameReply agree]
  split
  · have h := sameAfterFrame (b := b) (job := retryFin b) states agree
    exact .more ⟨congrArg (fun f => f &&& (~~~(128 : UInt64))) h.flags,
      h.losses,h.sent,h.conn,h.gate,h.packet,h.length⟩
  · exact .done states

end Quic.StreamOut.Registered
