import Proofs.QuicStreamReadARM64Branches
import Proofs.QuicStreamReadARM64Copy

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- The outer cursor either reaches a terminal branch, rejects the current
    link, or validates the whole chunk before payload access can begin. -/
inductive HeaderResult
  | terminal
  | rejected
  | checked
  deriving DecidableEq

structure HeaderPath where
  result : HeaderResult
  events : List Access
  cpu : CPU

def headerTest (base : Address) (s : CPU) : HeaderPath :=
  let link := reg s 7
  if link = 0#64 then
    ⟨.terminal, [idle base 28], advanceTo base 59 s⟩
  else
    let a := flags base 30 (advanceTo base 29 s) (maskFlags link)
    let vs := [idle base 28, idle base 29, idle base 30]
    if link &&& 7#64 ≠ 0#64 then
      ⟨.rejected, vs, advanceTo base 60 a⟩
    else
      let b := statusResult base 32 (advanceTo base 31 a) 9 (reg s 3) link
      let vs := vs ++ [idle base 31, idle base 32]
      if reg s 3 < link then
        ⟨.rejected, vs, advanceTo base 60 b⟩
      else
        let chunk := reg s 1 + link
        let c := put base 34 (advanceTo base 33 b) 10 chunk
        let len := s.mem.read64 (chunk + 8)
        let d := put base 35 c 2 len
        let vs := vs ++ [idle base 33, readAt base 34 (chunk + 8), idle base 35]
        if len = 0#64 then
          ⟨.rejected, vs, advanceTo base 60 d⟩
        else
          let e := flags base 37 (advanceTo base 36 d) (compareFlags (reg s 3 - link) len)
          let vs := vs ++ [idle base 36, idle base 37]
          if reg s 3 - link < len then
            ⟨.rejected, vs, advanceTo base 60 e⟩
          else
            let f := statusResult base 39 (advanceTo base 38 e) 0 (reg s 0) len
            let vs := vs ++ [idle base 38, idle base 39]
            if reg s 0 < len then
              ⟨.rejected, vs, advanceTo base 60 f⟩
            else
              ⟨.checked, vs ++ [readAt base 40 chunk],
                put base 41 (advanceTo base 40 f) 7 (s.mem.read64 chunk)⟩

theorem headerWalk {base resume : Address} {s : CPU}
    (ready : Ready base resume s) (pc : s.pc = site base 28)
    (readLength : (reg s 7 ≠ 0#64) → (reg s 7 &&& 7#64 = 0#64) → reg s 7 ≤ reg s 3 →
      s.mem.canRead (reg s 1 + reg s 7 + 8) 8 = true)
    (readNext : (reg s 7 ≠ 0#64) → (reg s 7 &&& 7#64 = 0#64) → reg s 7 ≤ reg s 3 →
      s.mem.canRead (reg s 1 + reg s 7) 8 = true) :
    Walk base resume (headerTest base s).events s (headerTest base s).cpu := by
  simp only [headerTest]
  have w₀ := stepCBZ (i := 28) (j := 59) (r := 7) (delta := 124)
    (by decide) rfl (by decide) ready pc
  by_cases null : reg s 7 = 0#64
  · rw [if_pos null] at w₀ ⊢
    exact w₀
  rw [if_neg null] at w₀ ⊢
  let a := flags base 30 (advanceTo base 29 s) (maskFlags (reg s 7))
  have ra : Ready base resume a := (ready.advanceTo _).flags _ _
  have w₁ : Walk base resume [idle base 29] (advanceTo base 29 s) a :=
    stepTest (i := 29) (r := 7) (by decide) rfl (ready.advanceTo 29) rfl
  have cond : ConditionHolds .NE a.pstate = decide (reg s 7 &&& 7#64 ≠ 0#64) := by
    change (!(reg s 7 &&& 7#64 == 0#64)) = _
    by_cases bad : reg s 7 &&& 7#64 = 0#64
    · rw [beq_iff_eq.mpr bad]
      exact (decide_eq_false (fun proof => proof bad)).symm
    · rw [beq_eq_false_iff_ne.mpr bad, decide_eq_true bad]
      rfl
  have w₂ := stepChoose (i := 30) (j := 60) (cc := .NE) (delta := 120)
    (by decide) rfl (by decide) ra rfl cond
  by_cases unaligned : reg s 7 &&& 7#64 ≠ 0#64
  · rw [if_pos unaligned] at w₂ ⊢
    exact w₀.append (w₁.append w₂)
  rw [if_neg unaligned] at w₂ ⊢
  have aligned : reg s 7 &&& 7#64 = 0#64 := Classical.not_not.mp unaligned
  let b := statusResult base 32 (advanceTo base 31 a) 9 (reg s 3) (reg s 7)
  have rb : Ready base resume b := (ra.advanceTo _).statusResult _ _ _ _
  have w₃ : Walk base resume [idle base 31] (advanceTo base 31 a) b := by
    have step := stepSub (i := 31) (d := 9) (a := 3) (b := 7) (set := true)
      (by decide) rfl (ra.advanceTo 31) rfl
    simpa only [if_true, reg_advanceTo, reg_flags] using step
  have w₄ := stepChoose (i := 32) (j := 60) (cc := .CC) (delta := 112)
    (by decide) rfl (by decide) rb rfl (conditionBelow (reg s 3) (reg s 7))
  by_cases beyond : reg s 3 < reg s 7
  · rw [if_pos beyond] at w₄ ⊢
    exact w₀.append (w₁.append (w₂.append (w₃.append w₄)))
  rw [if_neg beyond] at w₄ ⊢
  let chunk := reg s 1 + reg s 7
  let c := put base 34 (advanceTo base 33 b) 10 chunk
  let len := s.mem.read64 (chunk + 8)
  let d := put base 35 c 2 len
  have rc : Ready base resume c := (rb.advanceTo _).put _ _ _
  have rd : Ready base resume d := rc.put _ _ _
  have w₅ : Walk base resume [idle base 33] (advanceTo base 33 b) c := by
    have add := stepAdd (i := 33) (d := 10) (a := 1) (b := 7) (by decide) rfl (rb.advanceTo 33) rfl
    have p1 : reg b 1 = reg s 1 := reg_status_other _ _ _ _ _ _ _ (by decide : 1#5 ≠ 9#5)
    have p7 : reg b 7 = reg s 7 := reg_status_other _ _ _ _ _ _ _ (by decide : 7#5 ≠ 9#5)
    simpa only [reg_advanceTo, p1, p7] using add
  have w₆ : Walk base resume [readAt base 34 (chunk+8)] c d := by
    have ptr : reg c 10 = chunk := by simp [c]
    have allowed : c.mem.canRead (reg c 10 + 8) 8 = true := by
      rw [ptr]
      exact readLength null aligned (BitVec.not_lt.mp beyond)
    have load := stepLoad (i := 34) (d := 2) (r := 10) (off := 8) (by decide) rfl rc rfl allowed
    rw [ptr] at load
    exact load
  have lenReg : reg d 2 = len := by simp [d]
  have w₇ := stepCBZ (i := 35) (j := 60) (r := 2) (delta := 100)
    (by decide) rfl (by decide) rd rfl
  rw [lenReg] at w₇
  by_cases zero : len = 0#64
  · rw [if_pos zero] at w₇ ⊢
    exact w₀.append (w₁.append (w₂.append (w₃.append (w₄.append (w₅.append (w₆.append w₇))))))
  rw [if_neg zero] at w₇ ⊢
  let e := flags base 37 (advanceTo base 36 d) (compareFlags (reg s 3 - reg s 7) len)
  have re : Ready base resume e := (rd.advanceTo _).flags _ _
  have w₈ : Walk base resume [idle base 36] (advanceTo base 36 d) e := by
    have cmp := stepCmp (i := 36) (a := 9) (b := 2) (by decide) rfl (rd.advanceTo 36) rfl
    have z9 : reg d 9 = reg s 3 - reg s 7 := by
      rw [show reg d 9 = reg b 9 by simp [d, c]]
      exact readReg_writeSame (by decide)
    simpa only [reg_advanceTo, z9, lenReg] using cmp
  have w₉ := stepChoose (i := 37) (j := 60) (cc := .CC) (delta := 92)
    (by decide) rfl (by decide) re rfl (conditionBelow (reg s 3 - reg s 7) len)
  have early := w₀.append (w₁.append (w₂.append (w₃.append (w₄.append (w₅.append (w₆.append (w₇.append w₈)))))))
  by_cases oversized : reg s 3 - reg s 7 < len
  · rw [if_pos oversized] at w₉ ⊢
    exact early.append w₉
  rw [if_neg oversized] at w₉ ⊢
  let f := statusResult base 39 (advanceTo base 38 e) 0 (reg s 0) len
  have rf : Ready base resume f := (re.advanceTo _).statusResult _ _ _ _
  have w₁₀ : Walk base resume [idle base 38] (advanceTo base 38 e) f := by
    have sub := stepSub (i := 38) (d := 0) (a := 0) (b := 2) (set := true)
      (by decide) rfl (re.advanceTo 38) rfl
    have remain : reg e 0 = reg s 0 := by
      rw [show reg e 0 = reg b 0 by simp [e, d, c]]
      exact reg_status_other _ _ _ _ _ _ _ (by decide : 0#5 ≠ 9#5)
    have size : reg e 2 = len := lenReg
    simpa only [reg_advanceTo, remain, size, if_true] using sub
  have w₁₁ := stepChoose (i := 39) (j := 60) (cc := .CC) (delta := 84)
    (by decide) rfl (by decide) rf rfl (conditionBelow (reg s 0) len)
  by_cases budget : reg s 0 < len
  · rw [if_pos budget] at w₁₁ ⊢
    exact early.append (w₉.append (w₁₀.append w₁₁))
  rw [if_neg budget] at w₁₁ ⊢
  have w₁₂ : Walk base resume [readAt base 40 chunk] (advanceTo base 40 f)
      (put base 41 (advanceTo base 40 f) 7 (s.mem.read64 chunk)) := by
    have ptr : reg f 10 = chunk := by
      have other : reg f 10 = reg e 10 := reg_status_other _ _ _ _ _ _ _ (by decide : 10#5 ≠ 0#5)
      rw [other]
      simp [e, d, c]
    have allowed : (advanceTo base 40 f).mem.canRead (reg (advanceTo base 40 f) 10 + 0#64) 8 = true := by
      simp only [reg_advanceTo, ptr, BitVec.add_zero]
      exact readNext null aligned (BitVec.not_lt.mp beyond)
    have load := stepLoad (i := 40) (d := 7) (r := 10) (off := 0#64)
      (by decide) rfl (rf.advanceTo 40) rfl allowed
    simpa only [armRead, reg_advanceTo, ptr, BitVec.add_zero] using load
  exact early.append (w₉.append (w₁₀.append (w₁₁.append w₁₂)))

end Quic.StreamRead.ARM64
