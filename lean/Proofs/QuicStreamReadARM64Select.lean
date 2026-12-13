import Proofs.QuicStreamReadARM64Chunk

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def selected (base : Address) (s : CPU) : CPU :=
  let a := flags base 42 s (compareFlags (reg s 5) (reg s 2))
  if reg s 2 ≤ reg s 5 then
    let b := put base 58 (advanceTo base 57 a) 5 (reg s 5 - reg s 2)
    advanceTo base 28 b
  else if reg s 6 = 0#64 then advanceTo base 28 (advanceTo base 43 a)
  else
    let b := put base 45 (advanceTo base 44 (advanceTo base 43 a)) 10 (reg s 10 + 16)
    let c := put base 46 b 10 (reg s 10 + 16 + reg s 5)
    put base 47 c 2 (reg s 2 - reg s 5)

def selectionTrace (base : Address) (s : CPU) : List Access :=
  [idle base 41, idle base 42] ++
  if reg s 2 ≤ reg s 5 then [idle base 57, idle base 58]
  else [idle base 43] ++
    if reg s 6 = 0#64 then [] else [idle base 44, idle base 45, idle base 46]

theorem selectWalk {base resume : Address} {s : CPU} (ready : Ready base resume s)
    (pc : s.pc = site base 41) :
    Walk base resume (selectionTrace base s) s (selected base s) := by
  let a := flags base 42 s (compareFlags (reg s 5) (reg s 2))
  have ra : Ready base resume a := ready.flags _ _
  have w₀ : Walk base resume [idle base 41] s a :=
    stepCmp (i := 41) (a := 5) (b := 2) (by decide) rfl ready pc
  have w₁ := stepChoose (i := 42) (j := 57) (cc := .CS) (delta := 60)
    (by decide) rfl (by decide) ra rfl (conditionAboveEqual (reg s 5) (reg s 2))
  simp only [selectionTrace, selected]
  by_cases skip : reg s 2 ≤ reg s 5
  · rw [if_pos skip] at w₁
    simp only [skip, if_true]
    let b := put base 58 (advanceTo base 57 a) 5 (reg s 5 - reg s 2)
    have w₂ : Walk base resume [idle base 57] (advanceTo base 57 a) b :=
      stepSub (i := 57) (d := 5) (a := 5) (b := 2) (set := false)
        (by decide) rfl (ra.advanceTo 57) rfl
    have rb : Ready base resume b := (ra.advanceTo 57).put _ _ _
    have w₃ := stepBranch (i := 58) (j := 28) (delta := -120)
      (by decide) rfl (by decide) rb rfl
    exact w₀.append (w₁.append (w₂.append w₃))
  rw [if_neg skip] at w₁
  simp only [skip, if_false]
  have w₂ := stepCBZ (i := 43) (j := 28) (r := 6) (delta := -60)
    (by decide) rfl (by decide) (ra.advanceTo 43) rfl
  have count : reg (advanceTo base 43 a) 6 = reg s 6 := rfl
  rw [count] at w₂
  by_cases done : reg s 6 = 0#64
  · rw [if_pos done] at w₂
    simp only [done, if_true]
    exact w₀.append (w₁.append w₂)
  rw [if_neg done] at w₂
  simp only [done, if_false]
  let b := put base 45 (advanceTo base 44 (advanceTo base 43 a)) 10 (reg s 10 + 16)
  let c := put base 46 b 10 (reg s 10 + 16 + reg s 5)
  have rb : Ready base resume b := ((ra.advanceTo 43).advanceTo 44).put _ _ _
  have rc : Ready base resume c := rb.put _ _ _
  have w₃ : Walk base resume [idle base 44] (advanceTo base 44 (advanceTo base 43 a)) b :=
    stepAddImm (i := 44) (d := 10) (r := 10) (n := 16)
      (by decide) rfl ((ra.advanceTo 43).advanceTo 44) rfl
  have w₄ : Walk base resume [idle base 45] b c := by
    have src : reg b 10 = reg s 10 + 16 := by simp [b]
    have pos : reg b 5 = reg s 5 := by simp [b, a]
    have step := stepAdd (i := 45) (d := 10) (a := 10) (b := 5)
      (by decide) rfl rb rfl
    simpa only [src, pos] using step
  have w₅ : Walk base resume [idle base 46] c (put base 47 c 2 (reg s 2 - reg s 5)) := by
    have len : reg c 2 = reg s 2 := by simp [c, b, a]
    have pos : reg c 5 = reg s 5 := by simp [c, b, a]
    have step := stepSub (i := 46) (d := 2) (a := 2) (b := 5) (set := false)
      (by decide) rfl rc rfl
    simpa only [if_false, len, pos] using step
  exact w₀.append (w₁.append (w₂.append (w₃.append (w₄.append w₅))))

def resetSkip (base : Address) (s : CPU) : CPU :=
  advanceTo base 28 (put base 56 s 5 0)

theorem resetSkipWalk {base resume : Address} {s : CPU} (ready : Ready base resume s)
    (pc : s.pc = site base 55) :
    Walk base resume [idle base 55, idle base 56] s (resetSkip base s) := by
  have step := stepMove (i := 55) (d := 5) (r := .xzr) (by decide) rfl ready pc
  have back := stepBranch (i := 56) (j := 28) (delta := -112)
    (by decide) rfl (by decide) (ready.put 56 5 0) rfl
  exact step.append back

theorem terminalWalk {base resume : Address} {s : CPU}
    (ready : Ready base resume s) (pc : s.pc = site base 59) (link : reg s 30 = resume) :
    let exit := if reg s 0 = 0#64 then 64 else 60
    Walk base resume [idle base 59, idle base exit, idle base (exit+1)] s
      (statusTail resume exit (advanceTo base exit s)) := by
  dsimp only
  have test := stepCBZ (i := 59) (j := 64) (r := 0) (delta := 20)
    (by decide) rfl (by decide) ready pc
  by_cases empty : reg s 0 = 0#64
  · rw [if_pos empty] at test ⊢
    exact test.append (returnAt (Or.inr (Or.inr rfl)) (ready.advanceTo 64) rfl link)
  · rw [if_neg empty] at test ⊢
    exact test.append (returnAt (Or.inl rfl) (ready.advanceTo 60) rfl link)

end Quic.StreamRead.ARM64
