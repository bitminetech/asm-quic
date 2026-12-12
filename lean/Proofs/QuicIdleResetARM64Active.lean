import Proofs.QuicIdleResetARM64Deadline

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private theorem wordMaxStep (base : Word) (s : State) (ip : s.pc = addr base 34)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    Fetched (program base) s [plain base 34, plain base 35]
      (atPC base 36 (putReg (atPC base 35 (s.setPState (cmp (ptr s 9) (ptr s 10)))) 9
        (idealMax (ptr s 10) (ptr s 9)))) := by
  let a := ptr s 9
  let b := ptr s 10
  let q35 := atPC base 35 (s.setPState (cmp a b))
  let q36 := atPC base 36 (putReg q35 9 (idealMax b a))
  have s34 := cmpStep base 34 s 9 10 (by decide) image live ip (by decide +kernel)
  have s35 : Fetched (program base) q35 [plain base 35] q36 := by
    refine step1 base 35 (by decide) q35 q36
      (.condSelect .W64 .CSEL (.gpr 9) (.gpr 10) (.gpr 9) .CC)
      (by decide +kernel) rfl live image ?_ rfl
    change (putReg q35 9 (if ConditionHolds .CC (cmp a b) then b else a)).advancePC = _
    have predicate : ConditionHolds .CC (cmp a b) = decide (a.toNat < b.toNat) := by
      change (!(cmp a b).c) = _
      rw [cmpCarry]
      by_cases h : a.toNat < b.toNat
      · have other : ¬ b.toNat ≤ a.toNat := by omega
        simp [h, other]
      · have other : b.toNat ≤ a.toNat := by omega
        simp [h, other]
    rw [predicate]
    simp only [decide_eq_true_eq]
    exact pcAdvance base 35 _ rfl
  exact append s34 s35

private theorem overflowDouble (base : Word) (s : State) (ip : s.pc = addr base 30)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    Fetched (program base) s [plain base 30, plain base 31]
      (atPC base (if (ptr s 9+ptr s 9).toNat < (ptr s 9).toNat then 42 else 32)
        (addFlags s 11 (ptr s 9) (ptr s 9))) := by
  let u := atPC base 31 (addFlags s 11 (ptr s 9) (ptr s 9))
  have first := stepAdd base 30 s 11 9 9 (by decide) image live ip (by decide +kernel)
  have second := stepCond base 31 42 u .CS 44 (by decide) image live rfl (by decide +kernel) (by decide)
  rw [show ConditionHolds .CS u.pstate = decide ((ptr s 9+ptr s 9).toNat < (ptr s 9).toNat) from addCarry _ _] at second
  simp only [decide_eq_true_eq] at second
  exact append first second

private theorem overflowTriple (base : Word) (s : State) (ip : s.pc = addr base 32)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    Fetched (program base) s [plain base 32, plain base 33]
      (atPC base (if (ptr s 11+ptr s 9).toNat < (ptr s 9).toNat then 42 else 34)
        (addFlags s 9 (ptr s 11) (ptr s 9))) := by
  let u := atPC base 33 (addFlags s 9 (ptr s 11) (ptr s 9))
  have first := stepAdd base 32 s 9 11 9 (by decide) image live ip (by decide +kernel)
  have second := stepCond base 33 42 u .CS 36 (by decide) image live rfl (by decide +kernel) (by decide)
  rw [show ConditionHolds .CS u.pstate = decide ((ptr s 11+ptr s 9).toNat < (ptr s 9).toNat) from addCarry _ _] at second
  simp only [decide_eq_true_eq] at second
  exact append first second

theorem idleActive : IdleActiveExpected := by
  intro base s clock idle now pto e active
  have start := stepZero base 27 42 s 0 true 60 (by decide) e.image e.alive e.pc (by decide +kernel) (by decide)
  have nonzero : idle ≠ (0 : Word) := active
  cases pto with
  | none =>
    have status : ptr s 0 = 2 := e.status
    rw [status] at start
    change Fetched (program base) s [plain base 27] (atPC base 42 s) at start
    have clamp := deadlineClamp base 42 (Or.inl rfl) (atPC base 42 s) rfl e.alive e.image
    refine ⟨_, append start clamp, rfl, rfl, rfl, e.alive, ?_, ?_⟩
    · rw [show checkedIdle now idle none = finite by simp only [checkedIdle, if_neg nonzero, bind, Option.bind_none, reserveDisabled]]
      exact setSelf _ _ _ (by decide)
    · intro r _ r9 _ _
      exact setOther _ _ _ _ (by decide) r9
  | some p =>
    have status : ptr s 0 = 0 := e.status
    rw [status] at start
    change Fetched (program base) s [plain base 27] (atPC base 28 s) at start
    let q28 := atPC base 28 s
    let q29 := atPC base 29 (putReg q28 9 p)
    let q30 := atPC base 30 (putReg q29 10 idle)
    have loadP := stepSPRead base 28 q28 9 56 (by decide) e.image e.alive rfl e.aligned
      (e.stackRead 56 (by simp)) (by decide +kernel)
    change Fetched (program base) q28 _ (atPC base 29 (putReg q28 9 (s.mem.read64 (s.sp+56)))) at loadP
    rw [e.ptoSlot p rfl] at loadP
    have loadIdle := stepSPRead base 29 q29 10 40 (by decide) e.image e.alive rfl e.aligned
      (e.stackRead 40 (by simp)) (by decide +kernel)
    change Fetched (program base) q29 _ (atPC base 30 (putReg q29 10 (s.mem.read64 (s.sp+40)))) at loadIdle
    rw [e.idleSlot] at loadIdle
    have p30 : ptr q30 9 = p := by
      change ptr (putReg q29 10 idle) 9 = _
      rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 10)]
      exact setSelf _ _ _ (by decide)
    have idle30 : ptr q30 10 = idle := setSelf _ _ _ (by decide)
    have saved (r : BitVec 5) (r9 : r ≠ 9) (r10 : r ≠ 10) : ptr q30 r = ptr s r := by
      change ptr (putReg q29 10 idle) r = _
      rw [setOther _ _ _ _ (by decide) r10]
      exact setOther _ _ _ _ (by decide) r9
    have doubled := overflowDouble base q30 rfl e.alive e.image
    rw [p30] at doubled
    by_cases carry2 : (p+p).toNat < p.toNat
    · rw [if_pos carry2] at doubled
      let q42 := atPC base 42 (addFlags q30 11 p p)
      have clamp := deadlineClamp base 42 (Or.inl rfl) q42 rfl e.alive e.image
      refine ⟨atPC base 45 (putReg q42 9 finite), ?_, rfl, rfl, rfl, e.alive, ?_, ?_⟩
      · simpa only [activeOffsets, if_pos carry2] using append start (append loadP (append loadIdle (append doubled clamp)))
      · rw [show checkedIdle now idle (some p) = finite by simp only [checkedIdle, if_neg nonzero, bind, Option.bind_some, checkedAdd, if_pos carry2, Option.bind_none, reserveDisabled]]
        exact setSelf _ _ _ (by decide)
      · intro r _ r9 r10 r11
        change ptr (putReg q42 9 finite) r = _
        rw [setOther _ _ _ _ (by decide) r9]
        change ptr (putReg q30 11 (p+p)) r = _
        rw [setOther _ _ _ _ (by decide) r11, saved r r9 r10]
    · rw [if_neg carry2] at doubled
      let q32 := atPC base 32 (addFlags q30 11 p p)
      have double32 : ptr q32 11 = p+p := setSelf _ _ _ (by decide)
      have p32 : ptr q32 9 = p := by
        change ptr (putReg q30 11 (p+p)) 9 = _
        rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 11), p30]
      have idle32 : ptr q32 10 = idle := by
        change ptr (putReg q30 11 (p+p)) 10 = _
        rw [setOther _ _ _ _ (by decide) (by decide : (10 : BitVec 5) ≠ 11), idle30]
      have saved32 (r : BitVec 5) (r9 : r ≠ 9) (r10 : r ≠ 10) (r11 : r ≠ 11) : ptr q32 r = ptr s r := by
        change ptr (putReg q30 11 (p+p)) r = _
        rw [setOther _ _ _ _ (by decide) r11, saved r r9 r10]
      have tripled := overflowTriple base q32 rfl e.alive e.image
      rw [double32, p32] at tripled
      by_cases carry3 : (p+p+p).toNat < p.toNat
      · rw [if_pos carry3] at tripled
        let q42 := atPC base 42 (addFlags q32 9 (p+p) p)
        have clamp := deadlineClamp base 42 (Or.inl rfl) q42 rfl e.alive e.image
        refine ⟨atPC base 45 (putReg q42 9 finite), ?_, rfl, rfl, rfl, e.alive, ?_, ?_⟩
        · simpa only [activeOffsets, if_neg carry2, if_pos carry3] using append start
            (append loadP (append loadIdle (append doubled (append tripled clamp))))
        · rw [show checkedIdle now idle (some p) = finite by simp only [checkedIdle, if_neg nonzero, bind, Option.bind_some, checkedAdd, if_neg carry2, if_pos carry3, Option.bind_none, reserveDisabled]]
          exact setSelf _ _ _ (by decide)
        · intro r _ r9 r10 r11
          change ptr (putReg q42 9 finite) r = _
          rw [setOther _ _ _ _ (by decide) r9]
          change ptr (putReg q32 9 (p+p+p)) r = _
          rw [setOther _ _ _ _ (by decide) r9, saved32 r r9 r10 r11]
      · rw [if_neg carry3] at tripled
        let q34 := atPC base 34 (addFlags q32 9 (p+p) p)
        have triple34 : ptr q34 9 = p+p+p := setSelf _ _ _ (by decide)
        have idle34 : ptr q34 10 = idle := by
          change ptr (putReg q32 9 (p+p+p)) 10 = _
          rw [setOther _ _ _ _ (by decide) (by decide : (10 : BitVec 5) ≠ 9), idle32]
        have maximum := wordMaxStep base q34 rfl e.alive e.image
        let q35 := atPC base 35 (q34.setPState (cmp (ptr q34 9) (ptr q34 10)))
        let period := idealMax idle (p+p+p)
        let q36 := atPC base 36 (putReg q35 9 period)
        change Fetched (program base) q34 _ (atPC base 36 (putReg q35 9 (idealMax (ptr q34 10) (ptr q34 9)))) at maximum
        rw [idle34, triple34] at maximum
        let q37 := atPC base 37 (putReg q36 1 clock)
        let q38 := atPC base 38 (putReg q37 11 now)
        have loadClock := stepSPRead base 36 q36 1 24 (by decide) e.image e.alive rfl e.aligned
          (e.stackRead 24 (by simp)) (by decide +kernel)
        change Fetched (program base) q36 _ (atPC base 37 (putReg q36 1 (s.mem.read64 (s.sp+24)))) at loadClock
        rw [e.clockSlot] at loadClock
        have clock37 : ptr q37 1 = clock := setSelf _ _ _ (by decide)
        have loadNow := stepRegRead base 37 q37 11 1 0 (by decide) e.image e.alive rfl
          (by rw [clock37, show clock + 0 = clock from BitVec.add_zero clock]; exact e.clockRead) (by decide +kernel)
        change Fetched (program base) q37 _ (atPC base 38 (putReg q37 11 (s.mem.read64 (ptr q37 1+0)))) at loadNow
        rw [clock37, show clock + 0 = clock from BitVec.add_zero clock, e.clockValue] at loadNow
        have period38 : ptr q38 9 = period := by
          change ptr (putReg q37 11 now) 9 = _
          rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 11)]
          change ptr (putReg q36 1 clock) 9 = _
          rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 1)]
          exact setSelf _ _ _ (by decide)
        have now38 : ptr q38 11 = now := setSelf _ _ _ (by decide)
        obtain ⟨t, run, ip, live, sp, mem, result, regs⟩ :=
          deadlineTail base 38 (Or.inl rfl) q38 rfl e.alive e.image
        rw [period38, now38] at run result
        refine ⟨t, ?_, ip, mem, sp, live, ?_, ?_⟩
        · simpa only [activeOffsets, if_neg carry2, if_neg carry3, period] using append start
            (append loadP (append loadIdle (append doubled (append tripled
              (append maximum (append loadClock (append loadNow run)))))))
        · rw [result]
          simp only [checkedIdle, if_neg nonzero, checkedAdd, if_neg carry2, if_neg carry3,
            bind, Option.bind_some, period, idealMax]
        · intro r r1 r9 r10 r11
          rw [regs r r9]
          change ptr (putReg q37 11 now) r = _
          rw [setOther _ _ _ _ (by decide) r11]
          change ptr (putReg q36 1 clock) r = _
          rw [setOther _ _ _ _ (by decide) r1]
          change ptr (putReg q35 9 period) r = _
          rw [setOther _ _ _ _ (by decide) r9]
          change ptr (putReg q32 9 (p+p+p)) r = _
          rw [setOther _ _ _ _ (by decide) r9, saved32 r r9 r10 r11]

end Quic.IdleReset.ARM64
