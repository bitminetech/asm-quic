import Proofs.QuicStreamOutControlSame

namespace Quic.StreamOut

/-- With every requested queue slice preserved, the committed bytes agree as
    well as the packet prefix, counters and loss ranges. -/
structure Fixed (s t : State) : Prop where
  flags : s.flags = t.flags
  losses : s.losses = t.losses
  sent : s.sent = t.sent
  conn : s.connSent = t.connSent
  gate : s.gate = t.gate
  packet : ∀ i < 160, s.packet i = t.packet i
  wire : s.wire = t.wire

inductive FixedAttempt : Option (State × StreamFrame.Plan) → Option (State × StreamFrame.Plan) → Prop where
  | stopped : FixedAttempt none none
  | progress {s t : State} {p : StreamFrame.Plan} (same : Fixed s t) :
      FixedAttempt (some (s,p)) (some (t,p))

variable {s t : State} (q : Source) {v w : QueueView}

theorem Fixed.request_eq (h : Fixed s t) (off n : Nat) (fin : Bool) :
    request q s off n fin = request q t off n fin := by
  simp only [request,State.room,h.wire,h.gate]

private def applyFixed (s : State) (r : StreamFrame.Request) :
    StreamFrame.Result → Option (State × StreamFrame.Plan)
  | .sent p bytes => some (⟨s.flags,s.losses,s.sent,s.connSent,nextGate s.gate,
      (StreamFrame.Result.sent p bytes).packet r s.packet,s.wire ++ bytes⟩,p)
  | _ => none

def FrameAgreement (q : Source) (v w : QueueView) :=
  ∀ r : StreamFrame.Request, r.queue = q.queue → r.arena = q.arena →
    StreamFrame.reference r v.metadata v.payload = StreamFrame.reference r w.metadata w.payload

theorem Fixed.attempts (h : Fixed s t) (headers : FrameAgreement q v w)
    (off n : Nat) (fin : Bool) :
    FixedAttempt (attempt q v s off n fin) (attempt q w t off n fin) := by
  change FixedAttempt (applyFixed s (request q s off n fin) (StreamFrame.reference (request q s off n fin) v.metadata v.payload))
    (applyFixed t (request q t off n fin) (StreamFrame.reference (request q t off n fin) w.metadata w.payload))
  rw [h.request_eq q off n fin,headers (request q t off n fin) rfl rfl]
  cases StreamFrame.reference (request q t off n fin) w.metadata w.payload with
  | sent plan bytes =>
    refine .progress ⟨h.flags,h.losses,h.sent,h.conn,congrArg nextGate h.gate,?_,?_⟩
    · intro i hi
      simp only [StreamFrame.Result.packet,AddRef.append,h.packet i hi]
    · simp only [h.wire]
  | _ => exact .stopped

theorem Fixed.fresh (h : Fixed s t) (headers : FrameAgreement q v w) :
    Fixed (StreamOut.fresh q v s) (StreamOut.fresh q w t) := by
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
    refine ⟨?_,same.losses,rfl,congrArg (· + _) h.conn,same.gate,same.packet,same.wire⟩
    simp only [h.flags]

theorem Fixed.finish (h : Fixed s t) (headers : FrameAgreement q v w) :
    Fixed (StreamOut.finish q v s) (StreamOut.finish q w t) := by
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
      apply Fixed.fresh q _ headers
      exact ⟨congrArg (· &&& (~~~(128 : UInt64))) same.flags,same.losses,same.sent,
        same.conn,same.gate,same.packet,same.wire⟩
  · exact h.fresh q headers

theorem Fixed.resend (h : Fixed s t) (headers : FrameAgreement q v w) (fuel : Nat) :
    Fixed (StreamOut.resend q v s fuel) (StreamOut.resend q w t fuel) := by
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
      · exact ⟨same.flags,rfl,same.sent,same.conn,same.gate,same.packet,same.wire⟩
      · exact ih ⟨same.flags,rfl,same.sent,same.conn,same.gate,same.packet,same.wire⟩

theorem Fixed.control {s t : State} (h : Fixed s t) (q : Source) (c : Control) :
    Fixed (StreamOut.control q s c) (StreamOut.control q t c) := by
  rw [control_action,control_action]
  simp only [State.room,h.flags,h.gate,h.wire]
  cases c.action t.flags (q.room-t.wire.length) t.gate with
  | skip => exact h
  | clear =>
    exact ⟨by simp only [State.clear,h.flags],h.losses,h.sent,h.conn,h.gate,h.packet,h.wire⟩
  | gate =>
    refine ⟨by simp only [emitControl,State.clear,h.flags],h.losses,h.sent,h.conn,
      congrArg nextGate h.gate,?_,?_⟩
    · intro i hi
      simp only [emitControl,controlPacket,StreamRef.packetByte,AddRef.append,h.gate,h.packet i hi]
    · simp only [emitControl,h.wire]


theorem fixed_reference (flags : UInt64) (ls : Losses) (gate : MayElicit.Input)
    {before after : Packet} (packet : ∀ i < 160, before i = after i)
    (frames : FrameAgreement q v w) :
    Fixed (reference q v flags ls gate before) (reference q w flags ls gate after) := by
  have init : Fixed (initial q flags ls gate before) (initial q flags ls gate after) :=
    ⟨rfl,rfl,rfl,rfl,rfl,packet,rfl⟩
  have same : Fixed (controls q (initial q flags ls gate before)) (controls q (initial q flags ls gate after)) :=
    ((init.control q .reset).control q .stop).control q .credit
  unfold reference
  dsimp only
  have reset := congrArg (fun f => (f &&& (2048 : UInt64)) != 0) same.flags
  change (controls q (initial q flags ls gate before)).has 2048 =
    (controls q (initial q flags ls gate after)).has 2048 at reset
  rw [reset]
  split
  · exact same
  · exact same.resend q frames _

end Quic.StreamOut
