import Expected.QuicSetLossTimerRFCARM64Return

namespace Quic.SetLossTimer.RFC9002.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (addr eventAt)
open Quic.SetLossTimer.ARM64 (Event)

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

private def Clear (ret : Word) (xs : List Event) : Prop := ∀ e ∈ xs, e.1 ≠ ret

private theorem nilClear : Clear ret [] := by simp [Clear]
private theorem consClear : Clear ret (a :: xs) ↔ a.1 ≠ ret ∧ Clear ret xs := by simp [Clear]
private theorem appendClear : Clear ret (xs ++ ys) ↔ Clear ret xs ∧ Clear ret ys := by
  constructor
  · exact fun h => ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · exact fun ⟨a,b⟩ e m => (List.mem_append.mp m).elim (a e) (b e)

private theorem choice {p : Prop} [Decidable p] :
    Clear ret (if p then xs else ys) ↔ (if p then Clear ret xs else Clear ret ys) := by split <;> rfl

private theorem mapChoice {α β : Type} {p : Prop} [Decidable p] {f : α → β} {a b : List α} :
    (if p then a else b).map f = if p then a.map f else b.map f := by split <;> rfl

private theorem outsideAddr {base ret : Word} {i n : Nat}
    (away : n ≤ (ret - base).toNat) (small : 4 * i < n) : addr base i ≠ ret := by
  intro h
  subst ret
  unfold addr at away
  rw [BitVec.add_comm base, BitVec.add_sub_cancel,BitVec.toNat_ofNat] at away
  exact (Nat.not_lt.mpr away) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)

private theorem outsideSpace {base ret : Word} {i : Nat}
    (away : 64 ≤ (ret - base).toNat) (small : i < 64) : base + BitVec.ofNat 64 i ≠ ret := by
  intro h
  subst ret
  rw [BitVec.add_comm base, BitVec.add_sub_cancel,BitVec.toNat_ofNat] at away
  omega

private theorem leafClear {base ret : Word} (h : 192 ≤ (ret - base).toNat)
    (conn input output : Word) (w : Quic.PTOPeriodUncapped.PublicWords) :
    Clear ret ((publicFullTrace base conn input output w).map asEvent) := by
  simp (config := { maxSteps := 500000 }) (disch := decide) only [publicFullTrace, publicSuccessTrace, publicOverflowTrace,
    publicInvalidTrace, publicRouteTrace, mapChoice, List.map_append, List.map_cons, List.map_nil,
    appendClear, choice, consClear, nilClear, asEvent, eventAt, outsideAddr (base := base) (ret := ret) (n := 192) h, true_and, and_true, ite_self, ne_eq, not_false_eq_true]

variable {base ret : Word}

private theorem lookupClear (h : Outside base (spaceBase base) (ptoBase base) ret) (sp : Word) :
    Clear ret (stackSpaceTrace base sp) := by
  have space (i : Nat) (hi : i < 64) := outsideSpace h.2.1 hi
  simp only [stackSpaceTrace, consClear, nilClear]
  exact ⟨by simpa using space 0 (by decide), space 4 (by decide), space 8 (by decide),
    space 12 (by decide), space 16 (by decide), space 20 (by decide), space 24 (by decide), trivial⟩

private theorem computeClear (h : Outside base (spaceBase base) (ptoBase base) ret)
    (path : ProbeCall) (sp conn origin value : Word) (w : Quic.PTOPeriodUncapped.PublicWords) :
    Clear ret (publicProbeCompute path base sp conn origin value w) := by
  cases path <;> simp (config := { maxSteps := 500000 }) (disch := decide) only [publicProbeCompute, publicPeriodCall,
    publicPeriodReturn, publicOrigin, computedDeadlineTrace, ProbeCall.resume, ProbeCall.first,
    ProbeCall.addition, appendClear, choice, consClear, nilClear, outsideAddr (base := base) (ret := ret) (n := 464) h.1,
    leafClear h.2.2, true_and, and_true, ite_self, ne_eq, not_false_eq_true]

private theorem scanClear (h : Outside base (spaceBase base) (ptoBase base) ret)
    (sp conn flags : Word) (r : Recovery) (space : Space) :
    Clear ret (publicProbeSpace base sp conn flags r space) := by
  simp (config := { maxSteps := 500000 }) (disch := decide) only [publicProbeSpace, publicLookup, Scan.start, publicEligibility,
    List.map_cons, List.map_nil, appendClear, choice, consClear, nilClear, outsideAddr (base := base) (ret := ret) (n := 464) h.1,
    computeClear h, lookupClear h, true_and, and_true, ite_self, ne_eq, not_false_eq_true]

private theorem creditClear (h : Outside base (spaceBase base) (ptoBase base) ret)
    (conn role flags : Word) : Clear ret (amplificationTrace base conn role flags) := by
  apply appendClear.mpr
  constructor
  · simp (config := { maxSteps := 500000 }) (disch := decide) only [amplificationPrefixTrace, appendClear, choice, consClear, nilClear,
      outsideAddr (base := base) (ret := ret) (n := 464) h.1, true_and, and_true, ite_self, ne_eq, not_false_eq_true]
  · split
    · exact nilClear
    intro e m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp hi
    exact outsideAddr h.1 (i := i + 30) (by omega)

private theorem noReturn (h : Outside base (spaceBase base) (ptoBase base) ret) (s : State) :
    Clear ret (beforeCommit base s ++ commitTail base s) := by
  simp (config := { maxSteps := 500000 }) (disch := decide) only [beforeCommit, commitTail, lossScanTrace, prefixTrace, laterLossTrace,
    publicLookup, Scan.start, publicLossRead, publicLossGate, publicProbePart, publicAntiPart,
    publicAntiGate, publicPeerGate, appendClear, choice, consClear, nilClear, outsideAddr (base := base) (ret := ret) (n := 464) h.1,
    computeClear h, lookupClear h, scanClear h, creditClear h, true_and, and_true, ite_self, ne_eq, not_false_eq_true]

private theorem fetchPlain (p : Word) (ws : List (BitVec 32)) (s : State) :
    (Program.ofWords p ws).fetchMem s.mem s.pc = plainProgram.fetchMem s.mem s.pc := by
  simp [plainProgram, Program.ofWords, Program.fetchMem, Program.externAt?, Program.hookAtOff?]

private theorem timerPC (s : State) (i : Instr) : (Quic.SetLossTimer.ARM64.observe s i).1 = s.pc := by
  simp [Quic.SetLossTimer.ARM64.observe, Quic.PTOPeriod.ARM64.observe]
  split <;> rfl

private theorem timerPath (b : Word) (ran : Retired (program b) s es t)
    (h : Clear ret es) : Until ret s t := by
  induction ran with
  | done => exact .done _
  | next running fetch _ _ ih =>
    obtain ⟨head,tail⟩ := consClear.mp h
    rw [timerPC] at head
    refine .next head ?_ (ih tail)
    unfold program at fetch
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch]
    rfl

private theorem spacePath (b : Word) (ran : Quic.Rd8.ARM64.Fetched
    (Quic.Space.ARM64.program b) s es t) (h : Clear ret (es.map asEvent)) : Until ret s t := by
  induction ran with
  | done => exact .done _
  | next running fetch _ ih =>
    rw [List.map_cons] at h
    obtain ⟨head,tail⟩ := consClear.mp h
    refine .next head ?_ (ih tail)
    unfold Quic.Space.ARM64.program at fetch
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch]
    rfl

private theorem periodPath (b : Word) (ran : Quic.PTOPeriodUncapped.ARM64.Fetched
    (Quic.PTOPeriodUncapped.ARM64.program b) s es t) (h : Clear ret (es.map asEvent)) : Until ret s t := by
  induction ran with
  | done => exact .done _
  | next running fetch _ ih =>
    rw [List.map_cons] at h
    obtain ⟨head,tail⟩ := consClear.mp h
    refine .next head ?_ (ih tail)
    unfold Quic.PTOPeriodUncapped.ARM64.program at fetch
    rw [fetchPlain] at fetch
    unfold advance
    rw [fetch]
    rfl

private theorem linkedPath (run : LinkedFetched base s es t) (h : Clear ret es) : Until ret s t := by
  induction run with
  | done => exact .done _
  | timer head _ ih => exact Prefix.trans (timerPath _ head (appendClear.mp h).1) (ih (appendClear.mp h).2)
  | space head _ ih => exact Prefix.trans (spacePath _ head.1 (appendClear.mp h).1) (ih (appendClear.mp h).2)
  | period head _ ih => exact Prefix.trans (periodPath _ head.1 (appendClear.mp h).1) (ih (appendClear.mp h).2)

theorem LinkedFetched.untilReturn (h : Outside base (spaceBase base) (ptoBase base) ret)
    (run : LinkedFetched base s (beforeCommit base s ++ commitTail base s) t) : Until ret s t :=
  linkedPath run (noReturn h s)

end Quic.SetLossTimer.RFC9002.ARM64
