import Reference.QuicStreamOut
import Proofs.QuicStreamFrameBounds

namespace Quic.StreamOut

variable {q : Source} {v : QueueView} {s t : State} {p : StreamFrame.Plan}
  {offset n : Nat} {fin : Bool}

private theorem width (x : UInt64) (bound : x.toNat < 2^62) :
    (Vput.encode x bound).length ≤ 8 := by
  rw [Vput.encode_loopBytes,Vput.loopBytes_length]
  unfold Vput.widthClass
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem Control.fits (q : Source) (c : Control) : (c.encode q).length ≤ c.reserve := by
  have := width q.id q.idBound
  have := width q.appCode q.codeBound
  have := width q.rxMax q.rxBound
  have := width q.sent q.sentBound
  cases c <;> simp only [encode,reserve,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem gateStep {g : MayElicit.Input} (ok : MayElicit.allowed {g with needsReference := 1} = true) :
    (nextGate g).referenceCount.toNat = g.referenceCount.toNat + 1 ∧
    (nextGate g).referenceCount.toNat ≤ AddRef.capacity := by
  simp [MayElicit.allowed] at ok
  have lt : g.referenceCount.toNat < 6 := ok.1.2
  simp [nextGate,UInt64.toNat_add,AddRef.capacity]
  omega

structure Within (q : Source) (s : State) : Prop where
  room : s.wire.length ≤ q.room
  slots : s.gate.referenceCount.toNat ≤ AddRef.capacity

/-- Retransmission, FIN replay and control frames consume packet capacity.
    Only a first transmission may spend either flow-control credit. -/
structure Accounting (q : Source) (s : State) : Prop extends Within q s where
  charged : ∃ n ≤ min (min (q.queue.written - q.sent.toNat) (q.txMax - q.sent.toNat))
      (q.connMax - q.connSent), s.sent = q.sent.toNat + n ∧ s.connSent = q.connSent + n

structure Prior (q : Source) (s : State) : Prop extends Within q s where
  stream : s.sent = q.sent.toNat
  connection : s.connSent = q.connSent

theorem Prior.done (h : Prior q s) : Accounting q s :=
  ⟨h.toWithin,0,Nat.zero_le _,h.stream,h.connection⟩

theorem Prior.control (h : Prior q s) (c : Control) : Prior q (StreamOut.control q s c) := by
  unfold StreamOut.control
  split
  · exact h
  split
  · exact ⟨⟨h.room,h.slots⟩,h.stream,h.connection⟩
  split
  · next ok =>
    refine ⟨⟨?_,(gateStep ok.2).2⟩,h.stream,h.connection⟩
    change (s.wire ++ c.encode q).length ≤ q.room
    rw [List.length_append]
    have le := Nat.le_trans (c.fits q) ok.1
    unfold State.room at le
    have := h.room
    omega
  · exact h

theorem Prior.controls (h : Prior q s) : Prior q (StreamOut.controls q s) :=
  ((h.control .reset).control .stop).control .credit

structure Written (q : Source) (s t : State) (n : Nat) (fin : Bool) (p : StreamFrame.Plan) : Prop where
  room : t.wire.length ≤ q.room
  slots : t.gate.referenceCount.toNat ≤ AddRef.capacity
  appended : t.gate.referenceCount.toNat = s.gate.referenceCount.toNat + 1
  progress : s.wire.length < t.wire.length
  stream : t.sent = s.sent
  connection : t.connSent = s.connSent
  count : p.count ≤ n
  active : 0 < p.count ∨ p.fin = true
  last : p.fin = true ↔ fin = true ∧ p.count = n
  full : p.count < n → t.wire.length = q.room

theorem written (h : Within q s) (ok : attempt q v s offset n fin = some (t,p)) :
    Written q s t n fin p := by
  let r := request q s offset n fin
  unfold attempt at ok
  dsimp only at ok
  cases result : StreamFrame.reference r v.metadata v.payload with
  | sent plan wire =>
    change (match StreamFrame.reference r v.metadata v.payload with
      | .sent p bytes => some (⟨s.flags,s.losses,s.sent,s.connSent,nextGate s.gate,
          (StreamFrame.Result.sent p bytes).packet r s.packet,s.wire ++ bytes⟩,p)
      | _ => none) = some (t,p) at ok
    rw [result] at ok
    cases ok
    obtain ⟨gate,fit,eq,active,len,room,_⟩ := StreamFrame.sent result
    have step := gateStep (g := s.gate) gate
    have header := (StreamFrame.overheadBound r fit).1
    change wire.length ≤ q.room - s.wire.length at room
    have := h.room
    have cnt : p.count = min n (q.room - s.wire.length - StreamFrame.overhead r fit) := by rw [eq];rfl
    refine ⟨?_,step.2,step.1,?_,rfl,rfl,by omega,active,?_,?_⟩
    · change (s.wire ++ wire).length ≤ q.room
      rw [List.length_append];omega
    · change s.wire.length < (s.wire ++ wire).length
      rw [List.length_append];omega
    · rw [eq]
      simp [StreamFrame.plan,r,request]
    · intro short
      change (s.wire ++ wire).length = q.room
      rw [List.length_append];omega
  | deferred | invalid | tooSmall =>
    unfold r at result
    rw [result] at ok
    contradiction

theorem Written.prior (w : Written q s t n fin p) (h : Prior q s) : Prior q t :=
  ⟨⟨w.room,w.slots⟩,w.stream.trans h.stream,w.connection.trans h.connection⟩

theorem Prior.fresh (h : Prior q s) (v : QueueView) : Accounting q (StreamOut.fresh q v s) := by
  unfold StreamOut.fresh
  split
  · exact h.done
  split
  · exact h.done
  · next t p ok =>
    have w := written h.toWithin ok
    refine ⟨⟨w.room,w.slots⟩,p.count,?_,congrArg (· + p.count) h.stream,congrArg (· + p.count) h.connection⟩
    simpa only [allowance,h.stream,h.connection] using w.count

theorem Prior.finish (h : Prior q s) (v : QueueView) : Accounting q (StreamOut.finish q v s) := by
  unfold StreamOut.finish
  split
  · split
    · exact h.done
    · next t p ok =>
      have keep := (written h.toWithin ok).prior h
      have clear : Prior q (t.clear 128) := ⟨⟨keep.room,keep.slots⟩,keep.stream,keep.connection⟩
      exact clear.fresh v
  · exact h.fresh v

theorem Prior.resend (h : Prior q s) (v : QueueView) (fuel : Nat) :
    Accounting q (StreamOut.resend q v s fuel) := by
  induction fuel generalizing s with
  | zero =>
    rw [StreamOut.resend]
    split
    · exact h.finish v
    · exact h.done
  | succ fuel ih =>
    rw [StreamOut.resend]
    split
    · exact h.finish v
    dsimp only
    split
    · exact h.done
    · next t p ok =>
      have keep := (written h.toWithin ok).prior h
      have updated : Prior q {t with losses := s.losses.advance p.count} :=
        ⟨⟨keep.room,keep.slots⟩,keep.stream,keep.connection⟩
      split
      · exact updated.done
      · exact ih updated

theorem accounting (q : Source) (v : QueueView) (flags : UInt64) (ls : Losses)
    (gate : MayElicit.Input) (packet : Packet) (slots : gate.referenceCount.toNat ≤ AddRef.capacity) :
    Accounting q (reference q v flags ls gate packet) := by
  have start : Prior q (initial q flags ls gate packet) := ⟨⟨Nat.zero_le _,slots⟩,rfl,rfl⟩
  unfold reference
  dsimp only
  split
  · exact start.controls.done
  · exact start.controls.resend _ _

end Quic.StreamOut
