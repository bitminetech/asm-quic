import Expected.QuicShellBindResources

namespace Quic.ShellBind
open Quic.ShellSockaddr (OS)
open Quic.ShellSend (Peer)

variable (os : OS) (a : Peer) (e : Replies) (fd : Word)

theorem attach_held :
    Held os fd (attach os a e fd) ∧ (attach os a e fd).calls.length ≤ 6 := by
  constructor
  · unfold attach
    refine .use (by unfold buffer; rfl) (.use (by unfold buffer; rfl) (.use rfl ?_))
    split
    · exact .release
    · refine .use rfl ?_
      split
      · exact .release
      · exact .publish
  · unfold attach
    split
    · cases os <;> simp [Attempt.before,retire,cleanup]
    · split <;> cases os <;> simp [Attempt.before,retire,cleanup]

theorem options_held :
    Held os fd (options os a e fd) ∧ (options os a e fd).calls.length ≤ 7 := by
  obtain ⟨h,n⟩ := attach_held os a e fd
  unfold options
  split
  · split
    · refine ⟨.use rfl .release,?_⟩
      simp [Attempt.before,retire,cleanup]; split <;> decide
    · exact ⟨.use rfl h,Nat.succ_le_succ n⟩
  · exact ⟨h, Nat.le_succ_of_le n⟩

theorem configure_held (ok : validHandle os fd) :
    Held os fd (configure os a e fd) ∧ (configure os a e fd).calls.length ≤ 9 := by
  obtain ⟨h,n⟩ := options_held os a e fd
  cases os with
  | linux => exact ⟨h,Nat.le.step (Nat.le.step n)⟩
  | macos =>
    have mode : Borrow .macos fd (.fcntl ⟨fd,4,4⟩) :=
      ⟨rfl,rfl,ok,.inl ⟨rfl,rfl⟩⟩
    have flag : Borrow .macos fd (.fcntl ⟨fd,2,1⟩) :=
      ⟨rfl,rfl,ok,.inr ⟨rfl,rfl⟩⟩
    simp only [configure]
    split
    · exact ⟨.use mode .release,by simp [Attempt.before,retire,cleanup]⟩
    · split
      · exact ⟨.use mode (.use flag .release),by simp [Attempt.before,retire,cleanup]⟩
      · exact ⟨.use mode (.use flag h), Nat.succ_le_succ (Nat.succ_le_succ n)⟩
  | windows =>
    simp only [configure]
    split
    · exact ⟨.use ⟨rfl,rfl⟩ .release,by simp [Attempt.before,retire,cleanup]⟩
    · exact ⟨.use ⟨rfl,rfl⟩ (.use ⟨rfl,rfl,Nat.zero_lt_succ _,rfl,ok⟩ h),
        Nat.succ_le_succ (Nat.succ_le_succ n)⟩

variable {os e fd} {w : Input}

theorem acquired (h : Allowed os w e) :
    Started os w e (acquire os w.address e) ∧ (acquire os w.address e).calls.length ≤ 10 := by
  unfold acquire
  cases that : e.socket with
  | none =>
    refine ⟨⟨_,rfl,by rw [that]⟩,?_⟩
    simp [Attempt.before,cleanup]; split <;> decide
  | some fd =>
    obtain ⟨v,fresh⟩ := h.acquired _ that
    obtain ⟨use,bnd⟩ := configure_held os w.address e fd v
    exact ⟨⟨_,rfl,by rw [that]; exact ⟨v,fresh,use⟩⟩,Nat.succ_le_succ bnd⟩

theorem ownership (h : Allowed os w e) :
    Ownership os w e (attempt os w e) ∧ (attempt os w e).calls.length ≤ 12 := by
  obtain ⟨started,bnd⟩ := acquired h
  unfold Ownership attempt
  split
  · exact ⟨rfl,by decide⟩
  · split
    · by_cases hs : e.startup = 0
      · simp only [hs,ne_eq,not_true_eq_false,if_false,if_true]
        exact ⟨⟨_,rfl,started⟩,Nat.le.step (Nat.succ_le_succ bnd)⟩
      · simp only [if_pos (show e.startup ≠ 0 from hs),if_neg hs]
        exact ⟨⟨_,rfl,rfl⟩,by decide⟩
    · exact ⟨started,Nat.le.step (Nat.le.step bnd)⟩

theorem Held.terminal {x : Attempt} (h : Held os fd x) :
    x.outcome = .retired fd ∨ x.outcome = .bound fd := by
  induction h with
  | publish => exact .inr rfl
  | release => exact .inl rfl
  | use _ _ ih => exact ih

def Terminal (os : OS) (w : Input) (x : Attempt) :=
  x.outcome = .startupFailed ∨ x.outcome = .socketFailed ∨
  ∃ fd, validHandle os fd ∧ fd ∉ w.sockets ∧
    (x.outcome = .retired fd ∨ x.outcome = .bound fd)

theorem Started.terminal {x : Attempt} (h : Started os w e x) : Terminal os w x := by
  obtain ⟨t,rfl,ht⟩ := h
  cases f : e.socket with
  | none => rw [f] at ht; exact .inr (.inl (congrArg Attempt.outcome ht))
  | some fd =>
    rw [f] at ht
    exact .inr (.inr ⟨fd,ht.1,ht.2.1,ht.2.2.terminal⟩)

theorem Ownership.terminal {x : Attempt} (h : Ownership os w e x)
    (room : ¬ w.sockets.length ≥ 4) : Terminal os w x := by
  unfold Ownership at h
  rw [if_neg room] at h
  split at h
  · obtain ⟨t,rfl,ht⟩ := h
    split at ht
    · exact Started.terminal (x := t) ht
    · exact .inl (congrArg Attempt.outcome ht)
  · exact Started.terminal h

theorem obligations (hw : w.Valid os) (he : Allowed os w e) : Obligations os w e := by
  obtain ⟨own,bnd⟩ := ownership he
  by_cases full : w.sockets.length ≥ 4
  · have x : attempt os w e = ⟨[],.full⟩ := by simpa only [Ownership,if_pos full] using own
    refine ⟨own,?_,?_,?_,?_,bnd⟩
    · simp [result,x,finish,full]
    · intro room;omega
    · simp [result,x,finish]
    · unfold result;rw [x];exact hw
  · have invariants : (result os w e).status = 0 ∧
        (result os w e).active.length ≤ 4 ∧ (result os w e).active.Nodup ∧
        ∀ fd ∈ (result os w e).active, validHandle os fd := by
      unfold result
      rcases own.terminal full with s|s|⟨fd,ok,fresh,s|s⟩
      · rw [s];exact ⟨rfl,hw⟩
      · rw [s];exact ⟨rfl,hw⟩
      · rw [s];exact ⟨rfl,hw⟩
      · rw [s]
        simp only [finish,List.length_append,List.length_singleton,List.nodup_append,
          List.mem_append,List.mem_singleton]
        refine ⟨trivial,by omega,⟨hw.2.1,by simp,by simp; rintro _ hm rfl;exact fresh hm⟩,?_⟩
        rintro d (hm | rfl)
        · exact hw.2.2 d hm
        · exact ok
    exact ⟨own, by simp [invariants.1,full],fun _ => invariants.1,
      fun h => (h invariants.1).elim,invariants.2,bnd⟩

end Quic.ShellBind
