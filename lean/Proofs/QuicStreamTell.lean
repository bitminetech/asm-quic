import Reference.QuicStreamTell

namespace Quic.StreamTell

set_option maxHeartbeats 2500000

variable {q : Request} {s : State} {e : Notice}

@[simp] theorem Notice.le_length (w : Word) : (Notice.le w).length = 8 := by
  simp [Notice.le]

@[simp] theorem Notice.encode_length (w : Word) (n : Notice) :
    (n.encode w).length = n.size := by
  cases n <;> simp [Notice.encode, Notice.body, Notice.size] <;> omega

theorem Notice.geometry (n : Notice) : 24 ≤ n.size ∧ n.size % 8 = 0 := by
  cases n <;> simp [Notice.size] <;> omega

theorem commit (aligned : s.count % 8 = 0) (fits : e.size ≤ room q s) :
    let r : Action.Request := ⟨e.kind, e.size⟩
    Action.Admitted q.extent s.count r ∧
    Action.append q.extent s.count r =
      some ⟨(append s e).count, 24 + s.count, r⟩ ∧
    24 + (append s e).count + q.reserve ≤ q.extent := by
  have := e.geometry
  unfold room Room.available at fits
  simp only [Action.Admitted, Action.listHeader, Action.actionHeader, Action.append, append]
  rw [if_pos (by omega)]
  exact ⟨by omega, rfl, by omega⟩

def payload : Notice → List UInt8
  | .data xs => xs
  | _ => []

def bytes (s : State) := s.actions.flatMap payload ++ s.queue.flatMap Segment.data

def blocks (s : State) := s.released ++ s.queue.map Segment.block

structure Preserved (q : Request) (initial s : State) : Prop where
  count : s.count = initial.count + (encoded q s).length
  aligned : s.count % 8 = 0
  fits : s.count = initial.count ∨ 24 + s.count + q.reserve ≤ q.extent
  limit : initial.peerMax ≤ s.peerMax ∧ s.peerMax ≤ 2^60
  order : bytes s = initial.queue.flatMap Segment.data
  owns : blocks s = initial.queue.map Segment.block

variable {i : State}

theorem extend (h : Preserved q i s) (fit : e.size ≤ room q s) :
    (append s e).count = i.count + (encoded q (append s e)).length ∧
    (append s e).count % 8 = 0 ∧ 24 + (append s e).count + q.reserve ≤ q.extent := by
  refine ⟨?_, ?_, (commit h.aligned fit).2.2⟩
  · have hc := h.count
    simp [append, encoded] at hc ⊢
    omega
  · have := h.aligned
    have := e.geometry
    simp only [append]
    omega

theorem Preserved.notice (h : Preserved q i s) (fit : e.size ≤ room q s)
    (empty : payload e = []) : Preserved q i (append s e) := by
  obtain ⟨c,a,f⟩ := extend h fit
  refine ⟨c,a,.inr f,h.limit,?_,h.owns⟩
  simpa [bytes, append, empty] using h.order

theorem Preserved.set (h : Preserved q i s) (w : Word) :
    Preserved q i (setFlags s w) := ⟨h.count,h.aligned,h.fits,h.limit,h.order,h.owns⟩

theorem Preserved.creditChange (h : Preserved q i s) (c : StreamCredit.State) :
    Preserved q i {s with credit := c} :=
  ⟨h.count,h.aligned,h.fits,h.limit,h.order,h.owns⟩

theorem Preserved.mark (h : Preserved q i s) :
    Preserved q i {s with freed := true} :=
  ⟨h.count,h.aligned,h.fits,h.limit,h.order,h.owns⟩

theorem Preserved.peer (h : Preserved q i s) : Preserved q i (replenish q s) := by
  have := h.limit
  unfold replenish
  dsimp only
  split
  · exact ⟨h.count,h.aligned,h.fits,by dsimp only; omega,h.order,h.owns⟩
  · exact ⟨h.count,h.aligned,h.fits,h.limit,h.order,h.owns⟩

theorem Preserved.finish (h : Preserved q i s) : Preserved q i (StreamTell.finish q s) := by
  have c := h.creditChange (StreamCredit.reference q.windows s.credit)
  unfold StreamTell.finish
  dsimp only
  split
  · split <;> first | exact c.peer.mark | exact c.mark
  · exact c

theorem Preserved.ack (h : Preserved q i s) : Preserved q i (acknowledge q s) := by
  unfold acknowledge
  split
  · exact h.finish
  split
  · exact h
  · have a := h.notice (e := .acked (q.acked - s.ackTold))
        (by simp only [Notice.size]; omega) rfl
    exact Preserved.finish ⟨a.count,a.aligned,a.fits,a.limit,a.order,a.owns⟩

theorem Preserved.reset (h : Preserved q i s) : Preserved q i (StreamTell.reset q s) := by
  unfold StreamTell.reset
  split
  · exact h.ack
  split
  · exact h
  · exact ((h.notice (e := .reset q.code) (by simp only [Notice.size]; omega) rfl).set _).ack

theorem Preserved.finalSize (h : Preserved q i s) :
    Preserved q i (StreamTell.finalSize q s) := by
  unfold StreamTell.finalSize
  split
  · exact h.reset
  split
  · exact h
  · exact ((h.notice (e := .fin) (by simp only [Notice.size]; omega) rfl).set _).reset

theorem largest (n capacity : Nat) (space : 40 ≤ capacity) :
    let count := min n (capacity / 8 * 8 - 32)
    32 + (count + 7) / 8 * 8 ≤ capacity ∧
    (n ≠ 0 → 0 < count) ∧
    (∀ m, m ≤ n → 32 + (m + 7) / 8 * 8 ≤ capacity → m ≤ count) := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  intro m a b
  omega

theorem Preserved.receive (xs : List Segment) (h : Preserved q i s) (eq : s.queue = xs) :
    Preserved q i (StreamTell.receive q s xs) := by
  induction xs generalizing s with
  | nil => rw [StreamTell.receive]; exact h.finalSize
  | cons x xs ih =>
    rw [StreamTell.receive]
    split
    · exact h.finalSize
    split
    · exact h
    next space =>
      let n := min x.data.length (room q s / 8 * 8 - 32)
      have fit : (Notice.data (x.data.take n)).size ≤ room q s := by
        rw [Notice.size, List.length_take, Nat.min_eq_left (show n ≤ x.data.length from Nat.min_le_left ..)]
        exact (largest _ _ (Nat.le_of_not_lt space)).1
      obtain ⟨c,a,f⟩ := extend h fit
      have order := h.order
      have owns := h.owns
      simp only [bytes, blocks, eq, List.flatMap_cons, List.map_cons] at order owns
      change Preserved q i (if n < x.data.length then _ else _)
      split
      · refine ⟨c,a,.inr f,h.limit,?_,owns⟩
        simp only [bytes, takeData, retain, append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, payload, List.append_assoc]
        rw [← List.append_assoc (List.take _ _), List.take_append_drop]
        exact order
      · next full =>
        have done : x.data.take n = x.data := List.take_of_length_le (Nat.le_of_not_lt full)
        apply ih _ rfl
        refine ⟨c,a,.inr f,h.limit,?_,?_⟩
        · simp only [bytes, takeData, append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, payload, List.append_assoc]
          rw [show x.data.take (min x.data.length (room q s / 8 * 8 - 32)) = x.data from done]
          exact order
        · simpa [blocks, takeData, append] using owns

theorem conservation (q : Request) (s : State) (a : s.count % 8 = 0)
    (p : s.peerMax ≤ 2^60) (empty : s.actions = []) (fresh : s.released = []) :
    Preserved q s (reference q s) := by
  have init : Preserved q s s := by
    exact ⟨by simp [encoded,empty],a,.inl rfl,⟨Nat.le_refl _,p⟩,by simp [bytes,empty],
      by simp [blocks,fresh]⟩
  unfold reference
  split
  · exact init.receive _ rfl
  split
  · exact init
  split
  · exact init
  · have opened := init.notice (e := .opened q.connection q.tag)
        (by simp only [Notice.size]; omega) rfl
    exact (opened.set _).receive _ rfl

theorem Preserved.disjoint (h : Preserved q i s)
    (unique : (i.queue.map Segment.block).Nodup) :
    (s.released ++ s.queue.map Segment.block).Nodup := by
  rw [← h.owns] at unique
  exact unique

theorem resetSuppressesFin (q : Request) (s : State) (done : flags s &&& 256 ≠ 0) :
    finalSize q s = reset q s := by
  have mask : flags s &&& 24832 ≠ 0 := by
    intro h
    apply done
    rw [show (256 : Word) = 24832 &&& 256 by decide, ← BitVec.and_assoc, h]
    decide
  rw [finalSize, if_pos (Or.inl mask)]

end Quic.StreamTell
