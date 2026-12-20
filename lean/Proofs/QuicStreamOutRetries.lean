import Proofs.QuicStreamOut

namespace Quic.StreamOut

variable {q : Source} {v : QueueView} {s t : State} {p : StreamFrame.Plan}

/-- A retained range is nonempty and ends no later than the first-send cursor. -/
def Losses.Valid (ls : Losses) (base sent : Nat) : Prop :=
  ls.count ≤ 4 ∧ (∀ i, i < ls.count →
    base ≤ (ls.slot i).first ∧ (ls.slot i).first < (ls.slot i).stop ∧
    (ls.slot i).stop ≤ sent) ∧
    ∀ i j, i < j → j < ls.count → (ls.slot i).stop ≤ (ls.slot j).first

theorem Losses.Valid.advance {ls : Losses} {base sent : Nat}
    (h : ls.Valid base sent) (n : Nat) : (ls.advance n).Valid base sent := by
  obtain ⟨size,nonempty,ordered⟩ := h
  unfold Losses.advance
  dsimp only
  split
  · refine ⟨size,?_,?_⟩
    · intro i hi
      have f := nonempty i hi
      by_cases z : i = 0
      · subst i
        simp only [if_true]
        exact ⟨Nat.le_trans f.1 (Nat.le_add_right _ _),by assumption,f.2.2⟩
      · simpa only [if_neg z] using f
    · intro i j ij hj
      have nz : j ≠ 0 := by omega
      simp only [if_neg nz]
      split
      · subst i; exact ordered 0 j ij hj
      · exact ordered i j ij hj
  · unfold Losses.Valid
    dsimp only
    refine ⟨by omega,?_,?_⟩
    · intro i hi
      have lt : i+1 < ls.count := by omega
      simpa only [if_pos lt, Nat.succ_ne_zero, if_false] using nonempty (i+1) lt
    · intro i j ij hj
      have lt : i+1 < ls.count := by omega
      have rt : j+1 < ls.count := by omega
      simpa only [if_pos lt, if_pos rt, Nat.succ_ne_zero, if_false] using
        ordered (i+1) (j+1) (by omega) rt

def retry (q : Source) (v : QueueView) (s : State) :=
  let h := s.losses.slot 0
  attempt q v s h.first (h.stop-h.first) false

def advanced (s t : State) (p : StreamFrame.Plan) :=
  {t with losses := s.losses.advance p.count}

theorem exhausted (h : Within q s) (full : s.wire.length = q.room)
    (v : QueueView) : retry q v s = none := by
  cases eq : retry q v s with
  | none => rfl
  | some pair =>
    obtain ⟨t,p⟩ := pair
    have w := written h (v := v) (offset := (s.losses.slot 0).first)
      (n := (s.losses.slot 0).stop - (s.losses.slot 0).first) (fin := false) eq
    have := w.room
    have := w.progress
    omega

/-- The concrete loop also calls the writer after a short copy. Its room
    is then zero, so this last call cannot change the committed result. -/
inductive Retries (q : Source) (v : QueueView) : State → State → Nat → Prop where
  | empty (s : State) (done : s.losses.count = 0) :
      Retries q v s (finish q v s) 0
  | stop (s : State) (pending : s.losses.count ≠ 0) (failed : retry q v s = none) :
      Retries q v s s 1
  | send {s t u : State} {p : StreamFrame.Plan} {calls : Nat}
      (pending : s.losses.count ≠ 0) (sent : retry q v s = some (t,p))
      (tail : Retries q v (advanced s t p) u calls) :
      Retries q v s u (calls+1)

theorem retryLoop (h : Within q s) (v : QueueView) :
    ∃ calls ≤ s.losses.count + 1, Retries q v s (resend q v s s.losses.count) calls := by
  generalize fuel : s.losses.count = n
  induction n generalizing s with
  | zero =>
    rw [resend, if_pos fuel]
    exact ⟨0, by omega, .empty s fuel⟩
  | succ n ih =>
    have active : s.losses.count ≠ 0 := by omega
    rw [resend, if_neg active]
    change ∃ calls ≤ n+1+1, Retries q v s (match retry q v s with
      | none => s
      | some (t,p) =>
        if (s.losses.slot 0).first + p.count < (s.losses.slot 0).stop then advanced s t p
        else resend q v (advanced s t p) n) calls
    cases eq : retry q v s with
    | none => exact ⟨1,by omega,.stop s active eq⟩
    | some pair =>
      obtain ⟨t,p⟩ := pair
      have w := written h (v := v) (offset := (s.losses.slot 0).first)
        (n := (s.losses.slot 0).stop - (s.losses.slot 0).first) (fin := false) eq
      have next : Within q (advanced s t p) := ⟨w.room,w.slots⟩
      dsimp only
      split
      · next partialCopy =>
        have count : (advanced s t p).losses.count ≠ 0 := by
          simpa only [advanced,Losses.advance,if_pos partialCopy] using active
        have full : (advanced s t p).wire.length = q.room := w.full (by omega)
        exact ⟨2,by omega,.send active eq (.stop _ count (exhausted next full v))⟩
      · next complete =>
        have count : (advanced s t p).losses.count = n := by
          simp only [advanced,Losses.advance,if_neg complete,fuel,Nat.add_sub_cancel]
        obtain ⟨k,bound,tail⟩ := ih next count
        exact ⟨k+1,by omega,.send active eq tail⟩

end Quic.StreamOut
