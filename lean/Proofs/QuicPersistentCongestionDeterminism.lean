import Expected.QuicPersistentCongestionBaseline

namespace Quic.PersistentCongestion.Baseline

theorem x86_deterministic : X86Determinism := by
  intro base s a b t u first second len
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at len
  | next running instr rest ih =>
    cases second with
    | done => simp at len
    | @next nextState last other otherTrace _ otherInstr otherRest =>
      have same := Option.some.inj (instr.symm.trans otherInstr)
      subst other
      obtain ⟨sequence, final⟩ := ih _ _ otherRest (Nat.succ.inj len)
      exact ⟨congrArg (List.cons _) sequence,final⟩

theorem arm_deterministic : ARMDeterminism := by
  intro base s a b t u first second len
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at len
  | next running instr rest ih =>
    cases second with
    | done => simp at len
    | @next nextState last other otherTrace _ otherInstr otherRest =>
      have same := Option.some.inj (instr.symm.trans otherInstr)
      subst other
      obtain ⟨sequence, final⟩ := ih _ _ otherRest (Nat.succ.inj len)
      exact ⟨congrArg (List.cons _) sequence,final⟩

theorem rv_deterministic : RVDeterminism := by
  intro base s a b t u first second len
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at len
  | next event step rest ih =>
    cases second with
    | done => simp at len
    | @next _ otherState _ other _ otherEvent otherStep otherRest =>
      have sameEvent := Option.some.inj (event.symm.trans otherEvent)
      have sameState := (EStateM.Result.ok.inj (step.symm.trans otherStep)).2
      subst other
      subst otherState
      obtain ⟨sequence, final⟩ := ih _ _ otherRest (Nat.succ.inj len)
      exact ⟨congrArg (List.cons _) sequence,final⟩

end Quic.PersistentCongestion.Baseline
