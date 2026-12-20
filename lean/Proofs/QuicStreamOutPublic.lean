import Proofs.QuicStreamOutRetries
import Proofs.QuicStreamFramePublic

namespace Quic.StreamOut

/-- The two executions can transmit different stream bytes. Packet recovery
    data, flow credit, loss ranges, flags, and the committed length agree. -/
structure Same (s t : State) : Prop where
  flags : s.flags = t.flags
  losses : s.losses = t.losses
  sent : s.sent = t.sent
  conn : s.connSent = t.connSent
  gate : s.gate = t.gate
  packet : ∀ i < 160, s.packet i = t.packet i
  length : s.wire.length = t.wire.length

inductive SameAttempt : Option (State × StreamFrame.Plan) → Option (State × StreamFrame.Plan) → Prop where
  | stopped : SameAttempt none none
  | progress {s t : State} {p : StreamFrame.Plan} (same : Same s t) :
      SameAttempt (some (s,p)) (some (t,p))

variable {s t : State} (q : Source) {v w : QueueView}

theorem Same.request_eq (h : Same s t) (off n : Nat) (fin : Bool) :
    request q s off n fin = request q t off n fin := by
  simp only [request,State.room,h.length,h.gate]

private def applyFrame (s : State) (r : StreamFrame.Request) :
    StreamFrame.Result → Option (State × StreamFrame.Plan)
  | .sent p bytes => some (⟨s.flags,s.losses,s.sent,s.connSent,nextGate s.gate,
      (StreamFrame.Result.sent p bytes).packet r s.packet,s.wire ++ bytes⟩,p)
  | _ => none

private theorem separated (h : Same s t) (r : StreamFrame.Request)
    {a b : StreamFrame.Result} (agree : StreamFrame.SameOutput r a b) :
    SameAttempt (applyFrame s r a) (applyFrame t r b) := by
  cases agree with
  | deferred | invalid | tooSmall => exact .stopped
  | sent fit xs ys left right =>
    refine .progress ⟨h.flags,h.losses,h.sent,h.conn,congrArg nextGate h.gate,?_,?_⟩
    · intro i hi
      simp only [StreamFrame.Result.packet,AddRef.append,h.packet i hi]
    · simp only [List.length_append,h.length,left,right]

theorem Same.attempts (h : Same s t) (headers : v.metadata = w.metadata)
    (off n : Nat) (fin : Bool) :
    SameAttempt (attempt q v s off n fin) (attempt q w t off n fin) := by
  unfold attempt
  rw [h.request_eq q off n fin,headers]
  exact separated h (request q t off n fin) (StreamFrame.public_reference _ w.metadata v.payload w.payload)

theorem Same.fresh (h : Same s t) (headers : v.metadata = w.metadata) :
    Same (StreamOut.fresh q v s) (StreamOut.fresh q w t) := by
  have limit : allowance q s = allowance q t := by simp only [allowance,h.sent,h.conn]
  have last : wantFin q s = wantFin q t := by simp only [wantFin,State.has,h.flags,h.sent,limit]
  unfold StreamOut.fresh
  rw [last,limit,h.sent]
  split
  · exact h
  have paired := h.attempts q headers t.sent (allowance q t) (wantFin q t)
  generalize attempt q v s t.sent (allowance q t) (wantFin q t) = x at paired ⊢
  generalize attempt q w t t.sent (allowance q t) (wantFin q t) = y at paired ⊢
  cases paired with
  | stopped => exact h
  | progress same =>
    refine ⟨?_,same.losses,rfl,congrArg (· + _) h.conn,same.gate,same.packet,same.length⟩
    simp only [h.flags]

theorem Same.finish (h : Same s t) (headers : v.metadata = w.metadata) :
    Same (StreamOut.finish q v s) (StreamOut.finish q w t) := by
  have lost : s.has 128 = t.has 128 := by simp only [State.has,h.flags]
  unfold StreamOut.finish
  rw [lost,h.sent]
  split
  · have paired := h.attempts q headers q.queue.written 0 true
    generalize attempt q v s q.queue.written 0 true = x at paired ⊢
    generalize attempt q w t q.queue.written 0 true = y at paired ⊢
    cases paired with
    | stopped => exact h
    | progress same =>
      apply Same.fresh q _ headers
      exact ⟨congrArg (· &&& (~~~(128 : UInt64))) same.flags,same.losses,same.sent,
        same.conn,same.gate,same.packet,same.length⟩
  · exact h.fresh q headers

theorem Same.resend (h : Same s t) (headers : v.metadata = w.metadata) (fuel : Nat) :
    Same (StreamOut.resend q v s fuel) (StreamOut.resend q w t fuel) := by
  induction fuel generalizing s t with
  | zero =>
    rw [StreamOut.resend,StreamOut.resend,h.losses]
    split
    · exact h.finish q headers
    · exact h
  | succ n ih =>
    rw [StreamOut.resend,StreamOut.resend,h.losses]
    split
    · exact h.finish q headers
    dsimp only
    have paired := h.attempts q headers (t.losses.slot 0).first
        ((t.losses.slot 0).stop - (t.losses.slot 0).first) false
    generalize attempt q v s (t.losses.slot 0).first
        ((t.losses.slot 0).stop - (t.losses.slot 0).first) false = x at paired ⊢
    generalize attempt q w t (t.losses.slot 0).first
        ((t.losses.slot 0).stop - (t.losses.slot 0).first) false = y at paired ⊢
    cases paired with
    | stopped => exact h
    | progress same =>
      dsimp only
      split
      · exact ⟨same.flags,rfl,same.sent,same.conn,same.gate,same.packet,same.length⟩
      · exact ih ⟨same.flags,rfl,same.sent,same.conn,same.gate,same.packet,same.length⟩

theorem public_reference (flags : UInt64) (ls : Losses) (gate : MayElicit.Input)
    (packet : Packet) (headers : v.metadata = w.metadata) :
    Same (reference q v flags ls gate packet) (reference q w flags ls gate packet) := by
  let u := controls q (initial q flags ls gate packet)
  have same : Same u u := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,rfl⟩
  unfold reference
  dsimp only
  split
  · exact same
  · exact same.resend q headers _

end Quic.StreamOut
