import Proofs.QuicStreamReadARM64Memory

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def byteTrace (base src dst : Word) (lastRequested : Bool) : List Access :=
  [readWidth base 47 src 1, writeWidth base 48 dst 1,
   idle base 49, idle base 50, idle base 51, idle base 52] ++
  if lastRequested then [] else [idle base 53, idle base 54]

def byteLoadSite (base : Word) (s : CPU) : CPU :=
  put base 48 s 9 ((s.mem.read8 (reg s 10)).setWidth 64)

def byteStoreSite (base : Word) (s : CPU) : CPU :=
  storedByte base 49 (byteLoadSite base s) (reg s 4) (s.mem.read8 (reg s 10))

def byteAdvance (base : Word) (s : CPU) : CPU :=
  let stored := byteStoreSite base s
  let src := put base 50 stored 10 (reg s 10 + 1)
  let dst := put base 51 src 4 (reg s 4 + 1)
  statusResult base 52 dst 6 (reg s 6) 1

def afterByte (base : Word) (s : CPU) : CPU :=
  let next := byteAdvance base s
  if reg s 6 = 1#64 then advanceTo base 55 next
  else
    let len := statusResult base 54 (advanceTo base 53 next) 2 (reg s 2) 1
    advanceTo base (if reg s 2 = 1#64 then 55 else 47) len

@[simp] theorem reg_stored (base : Address) (i : Nat) (s : CPU)
    (p : Address) (v : Byte) (r : BitVec 5) :
    reg (storedByte base i s p v) r = reg s r := rfl

@[simp] theorem reg_status_other (base : Address) (i : Nat) (s : CPU)
    (d r : BitVec 5) (a b : Word) (different : r ≠ d) :
    reg (statusResult base i s d a b) r = reg s r :=
  readReg_writeOther different

theorem byteWalk {base resume : Word} {s : CPU} (ready : Ready base resume s)
    (pc : s.pc = site base 47)
    (src : s.mem.canRead (reg s 10) 1 = true)
    (dst : s.mem.canWrite (reg s 4) 1 = true)
    (apart : ∀ i < 264, reg s 4 ≠ address base i) :
    Walk base resume (byteTrace base (reg s 10) (reg s 4) (reg s 6 == 1))
      s (afterByte base s) := by
  let a := byteLoadSite base s
  let b := byteStoreSite base s
  let c := put base 50 b 10 (reg s 10 + 1)
  let d := put base 51 c 4 (reg s 4 + 1)
  let e := byteAdvance base s
  have rA : Ready base resume a := ready.put _ _ _
  have rB : Ready base resume b := rA.storeByte _ _ _ apart
  have rC : Ready base resume c := rB.put _ _ _
  have rD : Ready base resume d := rC.put _ _ _
  have rE : Ready base resume e := rD.statusResult _ _ _ _
  have wA : Walk base resume [readWidth base 47 (reg s 10) 1] s a := by
    simpa [byteLoadSite, a] using
      stepByte (i := 47) (d := 9) (r := 10) (off := 0) (by decide) rfl ready pc
        (by simpa using src)
  have wB : Walk base resume [writeWidth base 48 (reg s 4) 1] a b := by
    have pointer : reg a 4 = reg s 4 := by simp [a, byteLoadSite]
    have value : (reg a 9).setWidth 8 = s.mem.read8 (reg s 10) := by
      simp [a, byteLoadSite, BitVec.setWidth_setWidth_of_le]
    have permitted : a.mem.canWrite (reg a 4) 1 = true := by
      rw [pointer]
      exact dst
    have step := stepStoreByte (i := 48) (r := 4) (d := 9) (by decide) rfl rA rfl permitted
    rw [pointer, value] at step
    exact step
  have wC : Walk base resume [idle base 49] b c := by
    have ptr : reg b 10 = reg s 10 := by
      simp [b, byteStoreSite, byteLoadSite]
    simpa [ptr, c] using stepAddImm (i := 49) (d := 10) (r := 10) (n := 1)
      (by decide) rfl rB rfl
  have wD : Walk base resume [idle base 50] c d := by
    have ptr : reg c 4 = reg s 4 := by simp [c, b, byteStoreSite, byteLoadSite]
    simpa [ptr, d] using stepAddImm (i := 50) (d := 4) (r := 4) (n := 1)
      (by decide) rfl rC rfl
  have wE : Walk base resume [idle base 51] d e := by
    have count : reg d 6 = reg s 6 := by simp [d, c, b, byteStoreSite, byteLoadSite]
    simpa [count, e, byteAdvance, d, c, b] using stepSubsImm (i := 51)
      (d := 6) (r := 6) (n := 1) (by decide) rfl rD rfl
  have wBody := wA.append (wB.append (wC.append (wD.append wE)))
  have wFirst := stepCond (i := 52) (j := 55) (cc := .EQ) (delta := 12)
    (by decide) rfl (by decide) rE rfl
  have cond : ConditionHolds .EQ e.pstate = decide (reg s 6 = 1#64) :=
    compareZero _ _
  rw [cond] at wFirst
  by_cases last : reg s 6 = 1#64
  · have selected := decide_eq_true last
    rw [if_pos selected] at wFirst
    have bit : (reg s 6 == 1) = true := beq_iff_eq.mpr last
    rw [afterByte, if_pos last, byteTrace, bit]
    exact wBody.append wFirst
  · let f := advanceTo base 53 e
    let g' := statusResult base 54 f 2 (reg s 2) 1
    have rF : Ready base resume f := rE.advanceTo _
    have rG : Ready base resume g' := rF.statusResult _ _ _ _
    have len : reg f 2 = reg s 2 := by
      simp [f, e, byteAdvance, byteStoreSite, byteLoadSite]
    have wLen : Walk base resume [idle base 53] f g' := by
      simpa [len, g'] using stepSubsImm (i := 53) (d := 2) (r := 2) (n := 1)
        (by decide) rfl rF rfl
    have wBack := stepCond (i := 54) (j := 47) (cc := .NE) (delta := -28)
      (by decide) rfl (by decide) rG rfl
    have repeatBranch : ConditionHolds .NE g'.pstate = !decide (reg s 2 = 1#64) := by
      change (!(compareFlags (reg s 2) 1).z) = _
      exact congrArg (! ·) (compareZero (reg s 2) 1#64)
    rw [repeatBranch] at wBack
    have notSelected : ¬ decide (reg s 6 = 1#64) = true := fun h => last (of_decide_eq_true h)
    rw [if_neg notSelected] at wFirst
    have bit : (reg s 6 == 1) = false := beq_eq_false_iff_ne.mpr last
    rw [afterByte, if_neg last, byteTrace, bit]
    by_cases left : reg s 2 = 1#64
    · have stays : ¬ (!decide (reg s 2 = 1#64)) = true := by
        rw [decide_eq_true left]
        decide
      rw [if_neg stays] at wBack
      rw [if_pos left]
      exact wBody.append (wFirst.append (wLen.append wBack))
    · have again : (!decide (reg s 2 = 1#64)) = true := by
        rw [decide_eq_false left]
        decide
      rw [if_pos again] at wBack
      rw [if_neg left]
      exact wBody.append (wFirst.append (wLen.append wBack))

@[simp] theorem reg_status_same (base : Address) (i : Nat) (s : CPU)
    (d : BitVec 5) (a b : Word) (writable : d ≠ 31#5) :
    reg (statusResult base i s d a b) d = a - b :=
  readReg_writeSame writable

@[simp] theorem byteAdvanceRegs {base : Word} {s : CPU} :
    reg (byteAdvance base s) 10 = reg s 10 + 1 ∧
      reg (byteAdvance base s) 4 = reg s 4 + 1 ∧
      reg (byteAdvance base s) 6 = reg s 6 - 1 := by
  simp [byteAdvance, byteStoreSite, byteLoadSite]

theorem byteAdvanceUnchanged {base : Word} {s : CPU} {r : BitVec 5}
    (r₄ : r ≠ 4#5) (r₆ : r ≠ 6#5) (r₉ : r ≠ 9#5) (r₁₀ : r ≠ 10#5) :
    reg (byteAdvance base s) r = reg s r := by
  simp [byteAdvance, byteStoreSite, byteLoadSite, r₄, r₆, r₉, r₁₀]

theorem afterByteRegs (base : Word) (s : CPU) :
    reg (afterByte base s) 10 = reg s 10 + 1 ∧
      reg (afterByte base s) 4 = reg s 4 + 1 ∧
      reg (afterByte base s) 6 = reg s 6 - 1 ∧
      (reg s 6 ≠ 1#64 → reg (afterByte base s) 2 = reg s 2 - 1) := by
  unfold afterByte
  by_cases last : reg s 6 = 1#64
  · rw [if_pos last]
    exact ⟨byteAdvanceRegs.1, byteAdvanceRegs.2.1, byteAdvanceRegs.2.2,
      fun bad => (bad last).elim⟩
  · rw [if_neg last]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [reg_advanceTo, reg_status_other _ _ _ _ _ _ _ (by decide : 10#5 ≠ 2#5)] using
        (byteAdvanceRegs (base := base) (s := s)).1
    · simpa only [reg_advanceTo, reg_status_other _ _ _ _ _ _ _ (by decide : 4#5 ≠ 2#5)] using
        (byteAdvanceRegs (base := base) (s := s)).2.1
    · simpa only [reg_advanceTo, reg_status_other _ _ _ _ _ _ _ (by decide : 6#5 ≠ 2#5)] using
        (byteAdvanceRegs (base := base) (s := s)).2.2
    · intro _
      exact reg_status_same _ _ _ _ _ _ (by decide)

theorem afterByteUnchanged (base : Word) (s : CPU) {r : BitVec 5}
    (r₂ : r ≠ 2#5) (r₄ : r ≠ 4#5) (r₆ : r ≠ 6#5) (r₉ : r ≠ 9#5) (r₁₀ : r ≠ 10#5) :
    reg (afterByte base s) r = reg s r := by
  unfold afterByte
  split
  · exact byteAdvanceUnchanged r₄ r₆ r₉ r₁₀
  · exact (reg_status_other base 54 (advanceTo base 53 (byteAdvance base s)) 2 r _ _ r₂).trans
      (byteAdvanceUnchanged r₄ r₆ r₉ r₁₀)

theorem afterByteMemory (base : Word) (s : CPU) :
    (afterByte base s).mem = s.mem.write8 (reg s 4) (s.mem.read8 (reg s 10)) := by
  unfold afterByte
  split <;> rfl

theorem afterBytePC (base : Word) (s : CPU) :
    (afterByte base s).pc = site base (if reg s 6 = 1#64 ∨ reg s 2 = 1#64 then 55 else 47) := by
  unfold afterByte
  by_cases last : reg s 6 = 1#64
  · rw [if_pos last, if_pos (Or.inl last)]
    rfl
  · rw [if_neg last]
    have both : (reg s 6 = 1#64 ∨ reg s 2 = 1#64) ↔ reg s 2 = 1#64 :=
      ⟨fun q => q.resolve_left last, Or.inr⟩
    simp only [both]
    rfl

theorem afterByteReady (base resume : Word) (s : CPU) (ready : Ready base resume s)
    (apart : ∀ i < 264, reg s 4 ≠ address base i) :
    Ready base resume (afterByte base s) := by
  have loaded : Ready base resume (byteLoadSite base s) := ready.put _ _ _
  have stored : Ready base resume (byteStoreSite base s) := loaded.storeByte _ _ _ apart
  have step : Ready base resume (byteAdvance base s) :=
    ((stored.put _ _ _).put _ _ _).statusResult _ _ _ _
  unfold afterByte
  split
  · exact step.advanceTo _
  · exact ((step.advanceTo _).statusResult _ _ _ _).advanceTo _

theorem afterByteFrame (base : Word) (s : CPU) : CoreFrame s (afterByte base s) := by
  have loaded : CoreFrame s (byteLoadSite base s) := framePut _ _ _ _ _ (by decide)
  have stored : CoreFrame s (byteStoreSite base s) := loaded.trans (frameStore _ _ _ _ _)
  have step : CoreFrame s (byteAdvance base s) :=
    stored.trans <| (framePut _ _ _ _ _ (by decide)).trans <|
      (framePut _ _ _ _ _ (by decide)).trans <| frameStatus _ _ _ _ _ _ (by decide)
  unfold afterByte
  split
  · exact step.trans (framePC _ _)
  · exact step.trans <| (framePC _ _).trans <|
      (frameStatus _ _ _ _ _ _ (by decide)).trans <| framePC _ _

end Quic.StreamRead.ARM64
