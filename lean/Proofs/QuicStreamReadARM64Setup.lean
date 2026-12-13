import Proofs.QuicStreamReadARM64Capacity

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

def outerExtent (s : CPU) : Word := s.mem.read64 (reg s 3)
def inputOffset (s : CPU) : Word := s.mem.read64 (reg s 2)
def queueEnd (s : CPU) : Word := s.mem.read64 (reg s 0 + 96)
def queueStart (s : CPU) : Word := s.mem.read64 (reg s 0 + 88)
def queueLink (s : CPU) : Word := s.mem.read64 (reg s 0 + 72)

def available (s : CPU) : Word := queueEnd s - inputOffset s
def skipBytes (s : CPU) : Word := inputOffset s - queueStart s
def queued (s : CPU) : Word := available s + skipBytes s

def setupDest (base : Address) (s : CPU) : CPU :=
  let a := put base 9 s 4 (reg s 4 + reg s 5)
  let b := put base 10 a 5 (inputOffset s)
  let c := put base 11 b 3 (outerExtent s)
  let d := put base 12 c 9 (queueEnd s)
  put base 13 d 10 (queueEnd s >>> 62)

def setupAvailable (base : Address) (s : CPU) : CPU :=
  statusResult base 15 (advanceTo base 14 (setupDest base s)) 9 (queueEnd s) (inputOffset s)

def setupRequested (base : Address) (s : CPU) : CPU :=
  flags base 17 (advanceTo base 16 (setupAvailable base s)) (compareFlags (available s) (reg s 6))

def setupSkip (base : Address) (s : CPU) : CPU :=
  let a := put base 19 (advanceTo base 18 (setupRequested base s)) 10 (queueStart s)
  statusResult base 20 a 5 (inputOffset s) (queueStart s)

def setupBudget (base : Address) (s : CPU) : CPU :=
  let a := put base 22 (advanceTo base 21 (setupSkip base s)) 9 (queued s)
  flags base 23 a (compareFlags (outerExtent s) (queued s))

def setupArena (base : Address) (s : CPU) : CPU :=
  statusResult base 25 (advanceTo base 24 (setupBudget base s)) 3 (outerExtent s) 16

def afterSetup (base : Address) (s : CPU) : CPU :=
  if queueEnd s >>> 62 ≠ 0#64 then advanceTo base 60 (setupDest base s)
  else if queueEnd s < inputOffset s then advanceTo base 60 (setupAvailable base s)
  else if available s < reg s 6 then advanceTo base 60 (setupRequested base s)
  else if inputOffset s < queueStart s then advanceTo base 60 (setupSkip base s)
  else if outerExtent s < queued s then advanceTo base 60 (setupBudget base s)
  else if outerExtent s < 16#64 then advanceTo base 60 (setupArena base s)
  else
    let a := put base 27 (advanceTo base 26 (setupArena base s)) 7 (queueLink s)
    put base 28 a 0 (queued s)

def setupTrace (base : Address) (s : CPU) : List Access :=
  [idle base 8, readAt base 9 (reg s 2), readAt base 10 (reg s 3),
    readAt base 11 (reg s 0 + 96), idle base 12, idle base 13] ++
  if queueEnd s >>> 62 ≠ 0#64 then [] else
    [idle base 14, idle base 15] ++
    if queueEnd s < inputOffset s then [] else
      [idle base 16, idle base 17] ++
      if available s < reg s 6 then [] else
        [readAt base 18 (reg s 0 + 88), idle base 19, idle base 20] ++
        if inputOffset s < queueStart s then [] else
          [idle base 21, idle base 22, idle base 23] ++
          if outerExtent s < queued s then [] else
            [idle base 24, idle base 25] ++
            if outerExtent s < 16#64 then [] else [readAt base 26 (reg s 0 + 72), idle base 27]

structure SetupReads (s : CPU) : Prop where
  extent : s.mem.canRead (reg s 3) 8 = true
  offset : s.mem.canRead (reg s 2) 8 = true
  written : s.mem.canRead (reg s 0 + 96) 8 = true
  start : s.mem.canRead (reg s 0 + 88) 8 = true
  head : s.mem.canRead (reg s 0 + 72) 8 = true

private theorem setupFirst {base resume : Address} {s : CPU}
    (rd : Ready base resume s) (pc : s.pc = site base 8) (reads : SetupReads s) :
    Walk base resume [idle base 8, readAt base 9 (reg s 2), readAt base 10 (reg s 3),
      readAt base 11 (reg s 0 + 96), idle base 12] s (setupDest base s) ∧
    Ready base resume (setupDest base s) := by
  let a := put base 9 s 4 (reg s 4 + reg s 5)
  let b := put base 10 a 5 (inputOffset s)
  let c := put base 11 b 3 (outerExtent s)
  let d := put base 12 c 9 (queueEnd s)
  have ra : Ready base resume a := rd.put _ _ _
  have rb : Ready base resume b := ra.put _ _ _
  have rc : Ready base resume c := rb.put _ _ _
  have re : Ready base resume d := rc.put _ _ _
  have w₀ : Walk base resume [idle base 8] s a :=
    stepAdd (i := 8) (d := 4) (a := 4) (b := 5) (by decide) rfl rd pc
  have w₁ : Walk base resume [readAt base 9 (reg s 2)] a b := by
    have ptr : reg a 2 = reg s 2 := by simp [a]
    have allowed : a.mem.canRead (reg a 2 + 0#64) 8 = true := by
      simp only [ptr, BitVec.add_zero]
      exact reads.offset
    have step := stepLoad (i := 9) (d := 5) (r := 2) (off := 0#64) (by decide) rfl ra rfl allowed
    simpa only [ptr, armRead, BitVec.add_zero] using step
  have w₂ : Walk base resume [readAt base 10 (reg s 3)] b c := by
    have ptr : reg b 3 = reg s 3 := by simp [b,a]
    have allowed : b.mem.canRead (reg b 3 + 0#64) 8 = true := by
      simp only [ptr, BitVec.add_zero]
      exact reads.extent
    have step := stepLoad (i := 10) (d := 3) (r := 3) (off := 0#64) (by decide) rfl rb rfl allowed
    simpa only [ptr, armRead, BitVec.add_zero] using step
  have w₃ : Walk base resume [readAt base 11 (reg s 0 + 96)] c d := by
    have ptr : reg c 0 = reg s 0 := by simp [c,b,a]
    have allowed : c.mem.canRead (reg c 0 + 96) 8 = true := by
      rw [ptr]
      exact reads.written
    have step := stepLoad (i := 11) (d := 9) (r := 0) (off := 96) (by decide) rfl rc rfl allowed
    simpa only [ptr, armRead] using step
  have w₄ : Walk base resume [idle base 12] d (setupDest base s) := by
    have value : reg d 9 = queueEnd s := by simp [d]
    have step := stepShift62 (i := 12) (d := 10) (r := 9) (by decide) rfl re rfl
    simpa only [value] using step
  exact ⟨w₀.append (w₁.append (w₂.append (w₃.append w₄))), re.put _ _ _⟩

theorem setupWalk {base resume : Address} {s : CPU} (ready : Ready base resume s)
    (pc : s.pc = site base 8) (reads : SetupReads s) :
    Walk base resume (setupTrace base s) s (afterSetup base s) := by
  obtain ⟨front, firstReady⟩ := setupFirst ready pc reads
  let first := setupDest base s
  have endBits : reg first 10 = queueEnd s >>> 62 := by simp [first, setupDest]
  have w₁ := stepCBNZ (i := 13) (j := 60) (r := 10) (delta := 188)
    (by decide) rfl (by decide) firstReady rfl
  rw [endBits] at w₁
  change Walk base resume [idle base 13] first
    (advanceTo base (if queueEnd s >>> 62 ≠ 0#64 then 60 else 14) first) at w₁
  simp only [setupTrace, afterSetup]
  by_cases overflow : queueEnd s >>> 62 ≠ 0#64
  · rw [if_pos overflow] at w₁
    simp only [if_pos overflow]
    exact front.append w₁
  rw [if_neg overflow] at w₁
  simp only [if_neg overflow]
  let second := setupAvailable base s
  have secondReady : Ready base resume second := (firstReady.advanceTo _).statusResult _ _ _ _
  have w₂ : Walk base resume [idle base 14] (advanceTo base 14 first) second := by
    have left : reg first 9 = queueEnd s := by simp [first, setupDest]
    have right : reg first 5 = inputOffset s := by simp [first, setupDest]
    have step := stepSub (i := 14) (d := 9) (a := 9) (b := 5) (set := true)
      (by decide) rfl (firstReady.advanceTo 14) rfl
    simpa only [if_true, reg_advanceTo, left, right] using step
  have w₃ := stepChoose (i := 15) (j := 60) (cc := .CC) (delta := 180)
    (by decide) rfl (by decide) secondReady rfl (conditionBelow (queueEnd s) (inputOffset s))
  have path₁ := front.append (w₁.append w₂)
  by_cases beyond : queueEnd s < inputOffset s
  · rw [if_pos beyond] at w₃
    simp only [beyond, if_true]
    exact path₁.append w₃
  rw [if_neg beyond] at w₃
  simp only [beyond, if_false]
  let third := setupRequested base s
  have thirdReady : Ready base resume third := (secondReady.advanceTo _).flags _ _
  have w₄ : Walk base resume [idle base 16] (advanceTo base 16 second) third := by
    have room : reg second 9 = available s := reg_status_same _ _ _ _ _ _ (by decide)
    have count : reg second 6 = reg s 6 := by simp [second, setupAvailable, setupDest]
    have step := stepCmp (i := 16) (a := 9) (b := 6)
      (by decide) rfl (secondReady.advanceTo 16) rfl
    simpa only [reg_advanceTo, room, count] using step
  have w₅ := stepChoose (i := 17) (j := 60) (cc := .CC) (delta := 172)
    (by decide) rfl (by decide) thirdReady rfl (conditionBelow (available s) (reg s 6))
  have path₂ := path₁.append (w₃.append w₄)
  by_cases short : available s < reg s 6
  · rw [if_pos short] at w₅
    simp only [short, if_true]
    exact path₂.append w₅
  rw [if_neg short] at w₅
  simp only [short, if_false]
  let beforeSkip := put base 19 (advanceTo base 18 third) 10 (queueStart s)
  let fourth := setupSkip base s
  have skipReady : Ready base resume beforeSkip := (thirdReady.advanceTo _).put _ _ _
  have fourthReady : Ready base resume fourth := skipReady.statusResult _ _ _ _
  have w₆ : Walk base resume [readAt base 18 (reg s 0 + 88)] (advanceTo base 18 third) beforeSkip := by
    have ptr : reg third 0 = reg s 0 := by simp [third, setupRequested, setupAvailable, setupDest]
    have allowed : third.mem.canRead (reg third 0 + 88) 8 = true := by
      rw [ptr]
      exact reads.start
    have step := stepLoad (i := 18) (d := 10) (r := 0) (off := 88)
      (by decide) rfl (thirdReady.advanceTo 18) rfl allowed
    simpa only [reg_advanceTo, ptr, armRead] using step
  have w₇ : Walk base resume [idle base 19] beforeSkip fourth := by
    have left : reg beforeSkip 5 = inputOffset s := by
      simp [beforeSkip, third, setupRequested, setupAvailable, setupDest]
    have right : reg beforeSkip 10 = queueStart s := by simp [beforeSkip]
    have step := stepSub (i := 19) (d := 5) (a := 5) (b := 10) (set := true) (by decide) rfl skipReady rfl
    simpa only [if_true, left, right] using step
  have w₈ := stepChoose (i := 20) (j := 60) (cc := .CC) (delta := 160)
    (by decide) rfl (by decide) fourthReady rfl (conditionBelow (inputOffset s) (queueStart s))
  have path₃ := path₂.append (w₅.append (w₆.append w₇))
  by_cases stale : inputOffset s < queueStart s
  · rw [if_pos stale] at w₈
    simp only [stale, if_true]
    exact path₃.append w₈
  rw [if_neg stale] at w₈
  simp only [stale, if_false]
  let beforeBudget := put base 22 (advanceTo base 21 fourth) 9 (queued s)
  let fifth := setupBudget base s
  have budgetReady : Ready base resume beforeBudget := (fourthReady.advanceTo _).put _ _ _
  have fifthReady : Ready base resume fifth := budgetReady.flags _ _
  have w₉ : Walk base resume [idle base 21] (advanceTo base 21 fourth) beforeBudget := by
    have avail : reg fourth 9 = available s := by
      have left : reg fourth 9 = reg (setupAvailable base s) 9 := by simp [fourth, setupSkip, setupRequested]
      exact left.trans (reg_status_same _ _ _ _ _ _ (by decide))
    have skip : reg fourth 5 = skipBytes s := reg_status_same _ _ _ _ _ _ (by decide)
    have step := stepAdd (i := 21) (d := 9) (a := 9) (b := 5) (by decide) rfl (fourthReady.advanceTo 21) rfl
    simpa only [reg_advanceTo, avail, skip, queued] using step
  have w₁₀ : Walk base resume [idle base 22] beforeBudget fifth := by
    have extent : reg beforeBudget 3 = outerExtent s := by
      simp [beforeBudget, fourth, setupSkip, setupRequested, setupAvailable, setupDest]
    have retained : reg beforeBudget 9 = queued s := by simp [beforeBudget]
    have step := stepCmp (i := 22) (a := 3) (b := 9) (by decide) rfl budgetReady rfl
    simpa only [extent, retained] using step
  have w₁₁ := stepChoose (i := 23) (j := 60) (cc := .CC) (delta := 148)
    (by decide) rfl (by decide) fifthReady rfl (conditionBelow (outerExtent s) (queued s))
  have path₄ := path₃.append (w₈.append (w₉.append w₁₀))
  by_cases oversized : outerExtent s < queued s
  · rw [if_pos oversized] at w₁₁
    simp only [oversized, if_true]
    exact path₄.append w₁₁
  rw [if_neg oversized] at w₁₁
  simp only [oversized, if_false]
  let sixth := setupArena base s
  have sixthReady : Ready base resume sixth := (fifthReady.advanceTo _).statusResult _ _ _ _
  have w₁₂ : Walk base resume [idle base 24] (advanceTo base 24 fifth) sixth := by
    have extent : reg fifth 3 = outerExtent s := by
      simp [fifth, setupBudget, setupSkip, setupRequested, setupAvailable, setupDest]
    have step := stepSubsImm (i := 24) (d := 3) (r := 3) (n := 16) (by decide) rfl (fifthReady.advanceTo 24) rfl
    simpa only [reg_advanceTo, extent] using step
  have w₁₃ := stepChoose (i := 25) (j := 60) (cc := .CC) (delta := 140)
    (by decide) rfl (by decide) sixthReady rfl (conditionBelow (outerExtent s) 16#64)
  have path₅ := path₄.append (w₁₁.append w₁₂)
  by_cases small : outerExtent s < 16#64
  · rw [if_pos small] at w₁₃
    simp only [small, if_true]
    exact path₅.append w₁₃
  rw [if_neg small] at w₁₃
  simp only [small, if_false]
  let atHead := put base 27 (advanceTo base 26 sixth) 7 (queueLink s)
  have headReady : Ready base resume atHead := (sixthReady.advanceTo _).put _ _ _
  have w₁₄ : Walk base resume [readAt base 26 (reg s 0 + 72)] (advanceTo base 26 sixth) atHead := by
    have ptr : reg sixth 0 = reg s 0 := by
      simp [sixth, setupArena, setupBudget, setupSkip, setupRequested, setupAvailable, setupDest]
    have allowed : sixth.mem.canRead (reg sixth 0 + 72) 8 = true := by
      rw [ptr]
      exact reads.head
    have step := stepLoad (i := 26) (d := 7) (r := 0) (off := 72)
      (by decide) rfl (sixthReady.advanceTo 26) rfl allowed
    simpa only [reg_advanceTo, ptr, armRead] using step
  have w₁₅ : Walk base resume [idle base 27] atHead (put base 28 atHead 0 (queued s)) := by
    have remaining : reg atHead 9 = queued s := by
      simp [atHead, sixth, setupArena, setupBudget]
    have step := stepMove (i := 27) (d := 0) (r := g 9) (by decide) rfl headReady rfl
    simpa only [remaining] using step
  exact path₅.append (w₁₃.append (w₁₄.append w₁₅))

end Quic.StreamRead.ARM64
