import Expected.QuicTlsHashAccess
import Expected.QuicTlsHashX86_64Trace
import Proofs.QuicTlsHashX86_64Equal

namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile} {base : Val}

theorem Replay.deterministic {s t u : Cpu} {n : Nat}
    (a : Replay link base s n t) (b : Replay link base s n u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next running fetched tail ih =>
    cases b with
    | next _ other remaining =>
      cases fetched.symm.trans other
      exact ih remaining

theorem ObservedReplay.trans {s t out : Cpu} {a b : List Observation}
    (first : ObservedReplay link base s a t) (second : ObservedReplay link base t b out) :
    ObservedReplay link base s (a ++ b) out := by
  induction first with
  | done => exact second
  | next running fetched tail ih => exact .next running fetched (ih second)

theorem ObservedReplay.replay {s t : Cpu} {trace : List Observation}
    (x : ObservedReplay link base s trace t) : Replay link base s trace.length t := by
  induction x with
  | done => exact .done _
  | next running fetched tail ih => exact .next running fetched ih

theorem ObservedReplay.deterministic {s t u : Cpu} {a b : List Observation}
    (x : ObservedReplay link base s a t) (y : ObservedReplay link base s b u)
    (count : a.length = b.length) : a = b ∧ t = u := by
  induction x generalizing b u with
  | done =>
    cases y with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at count
  | next _ fetched rest ih =>
    cases y with
    | done => simp at count
    | next _ other last =>
      cases fetched.symm.trans other
      have ⟨same, endState⟩ := ih last (by simpa only [List.length_cons, Nat.succ.injEq] using count)
      exact ⟨congrArg (List.cons _) same, endState⟩

private def SameTrace (link : LinkProfile) (base sp : Val) (s t : Cpu) (n : Nat) (a b : Cpu) : Prop :=
  ∃ trace, ObservedReplay link base s trace a ∧ ObservedReplay link base t trace b ∧ trace.length = n ∧
    ∀ event ∈ trace, StackWordInCaller sp event.access

private theorem SameTrace.trans {sp : Val} {s t a b x y : Cpu} {m n : Nat}
    (first : SameTrace link base sp s t m a b) (second : SameTrace link base sp a b n x y) :
    SameTrace link base sp s t (m + n) x y := by
  obtain ⟨pre, pa, pb, pl, pm⟩ := first
  obtain ⟨post, qa, qb, ql, qm⟩ := second
  refine ⟨pre ++ post, pa.trans qa, pb.trans qb, by rw [List.length_append, pl, ql], ?_⟩
  intro event membership
  rcases List.mem_append.mp membership with inPre | inPost
  · exact pm event inPre
  · exact qm event inPost

private theorem from_one {s t : Cpu} {i : Instr} (run : Replay link base s 1 t)
    (fetched : fetch link base s = some i) : ObservedReplay link base s [observe i s] t := by
  cases run with
  | next live actual tail =>
    cases tail
    cases actual.symm.trans fetched
    exact .next live actual (.done _)

private theorem same_one {sp : Val} {s t a b : Cpu} {i : Instr}
    (ra : Replay link base s 1 a) (rb : Replay link base t 1 b)
    (fa : fetch link base s = some i) (fb : fetch link base t = some i)
    (pc : s.rip = t.rip) (next : a.rip = b.rip)
    (access : (observe i s).access = (observe i t).access)
    (safe : StackWordInCaller sp (observe i s).access) : SameTrace link base sp s t 1 a b := by
  have aTarget : step i s = a := by
    cases ra with
    | next live actual tail =>
      cases tail
      cases actual.symm.trans fa
      rfl
  have bTarget : step i t = b := by
    cases rb with
    | next live actual tail =>
      cases tail
      cases actual.symm.trans fb
      rfl
  have eq : observe i s = observe i t := by
    unfold observe at *
    congr 1
    rw [aTarget, bTarget, next]
  refine ⟨[observe i s], from_one ra fa, eq.symm ▸ from_one rb fb, rfl, ?_⟩
  intro event one
  cases List.mem_singleton.mp one
  exact safe

private theorem access_congr (i : Instr) {s t : Cpu} (sp : s.regs.rsp = t.regs.rsp) :
    (observe i s).access = (observe i t).access := by
  unfold observe
  rw [sp]

private theorem paired_pushes {a b : Cpu} (ea : EntryConditions link base a)
    (eb : EntryConditions link base b) (p : PublicEquivalent a b) (n : Nat) (fit : n ≤ 6) :
    SameTrace link base a.regs.rsp a b n (afterPush link a n) (afterPush link b n) := by
  induction n with
  | zero =>
    have ha : afterPush link a 0 = a := Replay.deterministic (pushes ea 0 (by decide)) (.done _)
    have hb : afterPush link b 0 = b := Replay.deterministic (pushes eb 0 (by decide)) (.done _)
    rw [ha, hb]
    exact ⟨[], .done _, .done _, rfl, by simp⟩
  | succ n ih =>
    let k : Fin 18 := ⟨n, by omega⟩
    have pc (s : Cpu) (e : EntryConditions link base s) :
        (afterPush link s n).rip = base + BitVec.ofNat 64 (instructions link)[k.val]!.1 := by
      change s.rip + _ = base + _
      rw [e.pc]
    have m (s : Cpu) (e : EntryConditions link base s) := afterPush_image e n (by omega)
    apply (ih (by omega)).trans
    refine same_one (push_step ea n (by omega)) (push_step eb n (by omega))
      (fetch_at link base _ k (m a ea) (pc a ea))
      (fetch_at link base _ k (m b eb) (pc b eb)) ((pc a ea).trans (pc b eb).symm) ?_ ?_ ?_
    · change a.rip + _ = b.rip + _
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - _ = b.regs.rsp - _
      rw [p.2.1]
    · have ins := (push_instruction (link := link) n (by omega)).1
      change StackWordInCaller a.regs.rsp (observe (instructions link)[n]!.2 (afterPush link a n)).access
      rw [ins]
      change StackWordInCaller a.regs.rsp (some (.write (spillAddress a n - 8#64)))
      rw [spill_one_less]
      exact Or.inr ⟨n, by omega, rfl⟩

private theorem paired_entry {a b : Cpu} (ea : EntryConditions link base a)
    (eb : EntryConditions link base b) (p : PublicEquivalent a b) :
    SameTrace link base a.regs.rsp a b 10 (entered link a) (entered link b) := by
  have aRuns := call_steps ea
  have bRuns := call_steps eb
  have ma := afterPush_image ea 6 (by decide)
  have mb := afterPush_image eb 6 (by decide)
  have first : SameTrace link base a.regs.rsp (afterPush link a 6) (afterPush link b 6) 1 (withGap link a) (withGap link b) := by
    refine same_one aRuns.1 bRuns.1 (fetch_at link base _ 6 ma ?_) (fetch_at link base _ 6 mb ?_) ?_ ?_ ?_ ?_
    · change a.rip + 10 = base + 10
      rw [ea.pc]
    · change b.rip + 10 = base + 10
      rw [eb.pc]
    · change a.rip + 10 = b.rip + 10
      rw [p.1]
    · change a.rip + 14 = b.rip + 14
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - 48 = b.regs.rsp - 48
      rw [p.2.1]
    · exact True.intro
  have second : SameTrace link base a.regs.rsp (withGap link a) (withGap link b) 1 (withOutput link a) (withOutput link b) := by
    refine same_one aRuns.2.1 bRuns.2.1 (fetch_at link base _ 7 ma ?_) (fetch_at link base _ 7 mb ?_) ?_ ?_ ?_ ?_
    · change a.rip + 14 = base + 14
      rw [ea.pc]
    · change b.rip + 14 = base + 14
      rw [eb.pc]
    · change a.rip + 14 = b.rip + 14
      rw [p.1]
    · change a.rip + 21 = b.rip + 21
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - 88 = b.regs.rsp - 88
      rw [p.2.1]
    · exact True.intro
  have third : SameTrace link base a.regs.rsp (withOutput link a) (withOutput link b) 1 (prepared link a) (prepared link b) := by
    refine same_one aRuns.2.2.1 bRuns.2.2.1 (fetch_at link base _ 8 ma ?_) (fetch_at link base _ 8 mb ?_) ?_ ?_ ?_ ?_
    · change a.rip + 21 = base + 21
      rw [ea.pc]
    · change b.rip + 21 = base + 21
      rw [eb.pc]
    · change a.rip + 21 = b.rip + 21
      rw [p.1]
    · change a.rip + 28 = b.rip + 28
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - 88 = b.regs.rsp - 88
      rw [p.2.1]
    · exact True.intro
  have fourth : SameTrace link base a.regs.rsp (prepared link a) (prepared link b) 1 (entered link a) (entered link b) := by
    refine same_one aRuns.2.2.2 bRuns.2.2.2 (fetch_at link base _ 9 ma ?_) (fetch_at link base _ 9 mb ?_) ?_ ?_ ?_ ?_
    · change a.rip + 28 = base + 28
      rw [ea.pc]
    · change b.rip + 28 = base + 28
      rw [eb.pc]
    · change a.rip + 28 = b.rip + 28
      rw [p.1]
    · change target link a.rip = target link b.rip
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - 88 = b.regs.rsp - 88
      rw [p.2.1]
    · refine Or.inl ?_
      change a.regs.rsp - 88#64 - 8#64 = a.regs.rsp - 96#64
      rw [BitVec.sub_sub]
      rfl
  exact ((((paired_pushes ea eb p 6 (by decide)).trans first).trans second).trans third).trans fourth

private theorem paired_pops {a b c d : Cpu} (ea : EntryConditions link base a)
    (eb : EntryConditions link base b) (p : PublicEquivalent a b)
    (ca : ShaReturn (entered link a) c) (cb : ShaReturn (entered link b) d)
    (n : Nat) (fit : n ≤ 6) :
    SameTrace link base a.regs.rsp (afterPop (link := link) a c 0) (afterPop (link := link) b d 0) n
      (afterPop (link := link) a c n) (afterPop (link := link) b d n) := by
  induction n with
  | zero => exact ⟨[], .done _, .done _, rfl, by simp⟩
  | succ n ih =>
    let k : Fin 18 := ⟨11 + n, by omega⟩
    have pc (s t : Cpu) (e : EntryConditions link base s) :
        (afterPop (link := link) s t n).rip = base + BitVec.ofNat 64 (instructions link)[k.val]!.1 := by
      change s.rip + _ = base + _
      rw [e.pc]
    apply (ih (by omega)).trans
    refine same_one (pop_step ea ca n (by omega)) (pop_step eb cb n (by omega))
      (fetch_at link base _ k (post_image ea (t := c) ca) (pc a c ea))
      (fetch_at link base _ k (post_image eb (t := d) cb) (pc b d eb)) ((pc a c ea).trans (pc b d eb).symm) ?_ ?_ ?_
    · change a.rip + _ = b.rip + _
      rw [p.1]
    · apply access_congr
      change a.regs.rsp - _ = b.regs.rsp - _
      rw [p.2.1]
    · have ins := (pop_instruction (link := link) n (by omega)).1
      change StackWordInCaller a.regs.rsp (observe (instructions link)[11+n]!.2 (afterPop (link := link) a c n)).access
      rw [ins]
      change StackWordInCaller a.regs.rsp (some (.read (spillAddress a (6-n))))
      exact Or.inr ⟨5-n, by omega, by
        unfold spillAddress
        rw [show 5 - n + 1 = 6 - n by omega]⟩

private theorem paired_exit {a b c d : Cpu} (ea : EntryConditions link base a)
    (eb : EntryConditions link base b) (p : PublicEquivalent a b)
    (ca : ShaReturn (entered link a) c) (cb : ShaReturn (entered link b) d) :
    SameTrace link base a.regs.rsp c d 8 (finished (link := link) a c) (finished (link := link) b d) := by
  have caPC := post_pc a c ca
  have cbPC := post_pc b d cb
  have first : SameTrace link base a.regs.rsp c d 1 (afterPop (link := link) a c 0) (afterPop (link := link) b d 0) := by
    refine same_one (adjust ea ca) (adjust eb cb)
      (fetch_at link base _ 10 (post_image ea (t := c) ca) ?_)
      (fetch_at link base _ 10 (post_image eb (t := d) cb) ?_) ?_ ?_ ?_ ?_
    · change c.rip = base + 33
      rw [caPC, ea.pc]
    · change d.rip = base + 33
      rw [cbPC, eb.pc]
    · rw [caPC, cbPC, p.1]
    · change a.rip + 37 = b.rip + 37
      rw [p.1]
    · apply access_congr
      rw [ca.2.1, cb.2.1]
      change a.regs.rsp - 96 + 8 = b.regs.rsp - 96 + 8
      rw [p.2.1]
    · exact True.intro
  have last : SameTrace link base a.regs.rsp (afterPop (link := link) a c 6) (afterPop (link := link) b d 6) 1
      (finished (link := link) a c) (finished (link := link) b d) := by
    refine same_one (returned ea ca) (returned eb cb)
      (fetch_at link base _ 17 (post_image ea (t := c) ca) ?_)
      (fetch_at link base _ 17 (post_image eb (t := d) cb) ?_) ?_ ?_ ?_ ?_
    · change a.rip + 47 = base + 47
      rw [ea.pc]
    · change b.rip + 47 = base + 47
      rw [eb.pc]
    · change a.rip + 47 = b.rip + 47
      rw [p.1]
    · exact p.2.2.2
    · apply access_congr
      change a.regs.rsp - 0 = b.regs.rsp - 0
      rw [p.2.1]
    · exact Or.inl (BitVec.sub_zero _)
  exact (first.trans (paired_pops ea eb p ca cb 6 (by decide))).trans last

theorem caller_trace : CallerTraceExpected := by
  intro link base a b ea eb p c d ra rb c' d' ca cb
  have aEntry := Replay.deterministic ra (replay_to_callee ea)
  have bEntry := Replay.deterministic rb (replay_to_callee eb)
  subst c
  subst d
  obtain ⟨pre, ar, br, pr, _⟩ := paired_entry ea eb p
  obtain ⟨post, ar', br', pr', _⟩ := paired_exit ea eb p ca cb
  exact ⟨pre, post, finished (link := link) a c', finished (link := link) b d', ar, br, pr, ar', br', pr'⟩

#print axioms caller_trace

theorem caller_stack_accesses {s t a out : Cpu} {pre post : List Observation}
    (entry : EntryConditions link base s)
    (before : ObservedReplay link base s pre a) (preCount : pre.length = 10)
    (result : ShaReturn a t) (after : ObservedReplay link base t post out) (postCount : post.length = 8) :
    ∀ event ∈ pre ++ post, StackWordInCaller s.regs.rsp event.access := by
  have same : PublicEquivalent s s := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨canonicalPre, replay, _, pn, validPre⟩ := paired_entry entry entry same
  have ⟨hp, hs⟩ := before.deterministic replay (preCount.trans pn.symm)
  subst a
  obtain ⟨canonicalPost, tail, _, qn, validPost⟩ := paired_exit entry entry same result result
  have hq := (after.deterministic tail (postCount.trans qn.symm)).1
  rw [hp, hq]
  intro event member
  rcases List.mem_append.mp member with preMember | postMember
  · exact validPre event preMember
  · exact validPost event postMember

end Quic.TlsHash.X86_64
