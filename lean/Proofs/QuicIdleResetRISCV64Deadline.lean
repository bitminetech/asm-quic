import Expected.QuicIdleResetRISCV64Deadline
import Proofs.QuicIdleResetRISCV64Flow

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

private theorem following (timer : Timer) (i : Nat) :
    4 * (timer.start + i) + 4 = timer.point (i + 1) := by unfold Timer.point; omega

private theorem hop (c : Invocation) (timer : Timer) (i d : Nat) :
    address c.base (4 * (timer.start + i)) + BitVec.ofNat 64 (4*d) =
      address c.base (4 * (timer.start + (i+d))) := by
  rw [addressAdd]
  congr 1 <;> omega

theorem clamp_equal : ClampExpected := by
  intro c e s timer frame pc
  let j := timer.start
  have catalog6 : words[j+6]? = some (0xffe00293,.ITYPE (-2,r 0,r 5,.ADDI)) := by
    cases timer <;> rfl
  have catalog7 : words[j+7]? = some (0x0080006f,.JAL (8,r 0)) := by
    cases timer <;> rfl
  let q := doneReg c s (j+6) .x5 finite
  have step6 := addImmediateStep c e s frame (j+6) 0xffe00293 (-2) (r 0) (r 5)
    .x5 0 finite catalog6 pc rfl rfl (by decide) (by simp [preserved,ScratchRegister])
  have pcQ : q.regs.get? .PC = some (address c.base (4 * (j+7))) :=
    (regNext c s (j+6) .x5 finite).trans (congrArg (fun n => some (address c.base n)) (following timer 6))
  have step7 := jumpAt c e q step6.2 (j+7) (j+9) 0x0080006f 8 catalog7 pcQ (hop c timer 7 2)
  let t := jumped c q (j+7) (address c.base (timer.point 9)) false
  refine ⟨t, join step6.1 step7.1, step7.2, rfl, read_put _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [t,q,jumped,doneReg,Bool.false_eq_true,if_false,read_put_other,read_put]
  · intro reg npc nn nx
    simp (disch := assumption) only [t,q,jumped,doneReg,staged,Bool.false_eq_true,if_false,read_put_other]

private theorem clockWord (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (catalog : words[j]? = some (word,.LOAD (0,r 11,r 6,false,8)))
    (atPC : s.regs.get? .PC = some (address c.base (4*j)))
    (clock : s.regs.get? .x11 = some c.clock) :
    Fetched s [(address c.base (4*j),some (c.clock,8),none)]
      (doneReg c s j .x6 (inputs c).clockUs) ∧
      Frame c (doneReg c s j .x6 (inputs c).clockUs) := by
  let z := staged c s j
  have frameZ : Frame c z := frameReg frame .nextPC _ (by simp [preserved,ScratchRegister])
  have isInput : c.clock ∈ inputsLocations c := by simp [inputsLocations]
  have grant := e.inputRead z frameZ c.clock isInput (inputUnchanged e frameZ isInput)
  have value : mappedBytes (liveMap c z) c.clock 8 = (inputs c).clockUs :=
    inputStable c z e frameZ c.clock isInput
  have atSrc := readX11 s c.clock clock
  have atStage := readX11 z c.clock (stageReg c s j .x11 (by decide) _ clock)
  have atAddr : c.clock + sign_extend (m := 64) (0 : BitVec 12) = c.clock := BitVec.add_zero _
  have wr : (wX_bits (r 6) (mappedBytes (liveMap c z) c.clock 8)).run z =
      .ok () (put z .x6 (inputs c).clockUs) := by rw [value]; rfl
  exact dataAt c e s frame j word 0 (r 11) (r 6) .x6 _ c.clock c.clock catalog atPC atAddr
    atSrc atStage grant wr (by decide) (by simp [preserved,ScratchRegister])

private theorem clockPointer (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (catalog : words[j]? = some (word,.LOAD (16,r 2,r 11,false,8)))
    (atPC : s.regs.get? .PC = some (address c.base (4*j)))
    (sp : s.regs.get? .x2 = some (frameBase c))
    (saved : mappedBytes (liveMap c s) (slot c 2) 8 = c.clock) :
    Fetched s [(address c.base (4*j),some (slot c 2,8),none)] (doneReg c s j .x11 c.clock) ∧
      Frame c (doneReg c s j .x11 c.clock) := by
  let z := staged c s j
  have frameZ : Frame c z := frameReg frame .nextPC _ (by simp [preserved,ScratchRegister])
  have grant := e.localRead z frameZ 2 (by decide)
  have value : mappedBytes (liveMap c z) (slot c 2) 8 = c.clock := saved
  have atSrc := readX2 s (frameBase c) sp
  have atStage := readX2 z (frameBase c) (stageReg c s j .x2 (by decide) _ sp)
  have wr : (wX_bits (r 11) (mappedBytes (liveMap c z) (slot c 2) 8)).run z =
      .ok () (put z .x11 c.clock) := by rw [value]; rfl
  exact dataAt c e s frame j word 16 (r 2) (r 11) .x11 _ (slot c 2) (frameBase c) catalog atPC rfl
    atSrc atStage grant wr (by decide) (by simp [preserved,ScratchRegister])

theorem sum_equal : SumExpected := by
  intro c e s timer interval frame pc sp atInterval clockSaved
  let j := timer.start
  let now := (inputs c).clockUs
  let total := interval + now
  have c0 : words[j+0]? = some (0x01013583,.LOAD (16,r 2,r 11,false,8)) := by cases timer <;> rfl
  have c1 : words[j+1]? = some (0x0005b303,.LOAD (0,r 11,r 6,false,8)) := by cases timer <;> rfl
  have c2 : words[j+2]? = some (0x006282b3,.RTYPE (r 6,r 5,r 5,.ADD)) := by cases timer <;> rfl
  have c3 : words[j+3]? = some (0x0062e663,.BTYPE (12,r 6,r 5,.BLTU)) := by cases timer <;> rfl
  have c4 : words[j+4]? = some (0xfff00313,.ITYPE (-1,r 0,r 6,.ADDI)) := by cases timer <;> rfl
  have c5 : words[j+5]? = some (0x00629863,.BTYPE (16,r 6,r 5,.BNE)) := by cases timer <;> rfl
  let a := doneReg c s (j+0) .x11 c.clock
  have e0 := clockPointer c e s frame (j+0) 0x01013583 c0 pc sp clockSaved
  have pcA : a.regs.get? .PC = some (address c.base (timer.point 1)) :=
    (regNext c s (j+0) .x11 c.clock).trans (congrArg (fun n => some (address c.base n)) (following timer 0))
  let b := doneReg c a (j+1) .x6 now
  have e1 := clockWord c e a e0.2 (j+1) 0x0005b303 c1 pcA (regValue c s (j+0) .x11 _ (by decide))
  have pcB : b.regs.get? .PC = some (address c.base (timer.point 2)) :=
    (regNext c a (j+1) .x6 now).trans (congrArg (fun n => some (address c.base n)) (following timer 1))
  have rg5 : b.regs.get? .x5 = some interval := by
    simp (disch := decide) only [b,a,doneReg,staged,read_put_other]
    exact atInterval
  have rg6 : b.regs.get? .x6 = some now := regValue c a (j+1) .x6 _ (by decide)
  let d := doneReg c b (j+2) .x5 total
  have e2 := addStep c e b e1.2 (j+2) 0x006282b3 (r 5) (r 6) (r 5) .x5 interval now total
    c2 pcB (readX5 _ _ (stageReg c b (j+2) .x5 (by decide) _ rg5))
    (readX6 _ _ (stageReg c b (j+2) .x6 (by decide) _ rg6)) rfl (by decide)
    (by simp [preserved,ScratchRegister])
  have pcD : d.regs.get? .PC = some (address c.base (timer.point 3)) :=
    (regNext c b (j+2) .x5 total).trans (congrArg (fun n => some (address c.base n)) (following timer 2))
  have d5 : d.regs.get? .x5 = some total := regValue c b (j+2) .x5 _ (by decide)
  have d6 : d.regs.get? .x6 = some now :=
    (regOther c b (j+2) .x5 total .x6 (by decide) (by decide) (by decide)).trans rg6
  let carry := branchResult total now .BLTU
  let g := branchState c d (4 * (j+3)+4) (timer.point 6) carry
  have e3 := branchAt c e d e2.2 (j+3) (j+6) 0x0062e663 12 (r 5) (r 6) .BLTU total now
    c3 (Or.inr (Or.inl rfl)) pcD (hop c timer 3 3)
    (readX5 _ _ (stageReg c d (j+3) .x5 (by decide) _ d5))
    (readX6 _ _ (stageReg c d (j+3) .x6 (by decide) _ d6))
  have head := join e0.1 (join e1.1 (join e2.1 e3.1))
  have preserves (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
      (x5 : reg ≠ .x5) (x6 : reg ≠ .x6) (x11 : reg ≠ .x11) :
      g.regs.get? reg = s.regs.get? reg := by
    simp (disch := assumption) only [g,d,b,a,branchState,doneReg,staged,read_put_other]
  have g5 : g.regs.get? .x5 = some total :=
    (branchReg c d _ _ _ .x5 (by decide) (by decide)).trans d5
  by_cases overflow : total.toNat < now.toNat
  · have taken : carry = true := decide_eq_true overflow
    obtain ⟨t, suffix, frameT, mem, pcT, value, kept⟩ := clamp_equal c e g timer e3.2
      (takenPc c d _ _ taken)
    have sumEq : checkedAdd interval now = none := by
      unfold checkedAdd
      rw [if_pos overflow]
    have keeps (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
        (x5 : reg ≠ .x5) (x6 : reg ≠ .x6) (x11 : reg ≠ .x11) :
        t.regs.get? reg = s.regs.get? reg :=
      (kept reg pc next x5).trans (preserves reg pc next x5 x6 x11)
    refine ⟨t, ?_, frameT, mem, pcT, ?_, ?_, keeps .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      keeps .x13 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · unfold Timer.sumTrace
      rw [show checkedAdd interval (inputs c).clockUs = none from sumEq]
      exact join head suffix
    · rw [show checkedAdd interval (inputs c).clockUs = none from sumEq]
      exact value
    · exact (keeps .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  · have taken : carry = false := decide_eq_false overflow
    have pcG : g.regs.get? .PC = some (address c.base (timer.point 4)) :=
      (fallPc c d _ _ taken).trans (congrArg (fun n => some (address c.base n)) (following timer 3))
    let k := doneReg c g (j+4) .x6 disabled
    have e4 := addImmediateStep c e g e3.2 (j+4) 0xfff00313 (-1) (r 0) (r 6) .x6 0 disabled
      c4 pcG rfl rfl (by decide) (by simp [preserved,ScratchRegister])
    have pcK : k.regs.get? .PC = some (address c.base (timer.point 5)) :=
      (regNext c g (j+4) .x6 disabled).trans (congrArg (fun n => some (address c.base n)) (following timer 4))
    have k5 : k.regs.get? .x5 = some total :=
      (regOther c g (j+4) .x6 disabled .x5 (by decide) (by decide) (by decide)).trans g5
    have k6 : k.regs.get? .x6 = some disabled := regValue c g (j+4) .x6 _ (by decide)
    let take := branchResult total disabled .BNE
    let m := branchState c k (4 * (j+5)+4) (timer.point 9) take
    have e5 := branchAt c e k e4.2 (j+5) (j+9) 0x00629863 16 (r 5) (r 6) .BNE total disabled
      c5 (Or.inr (Or.inr (Or.inr rfl))) pcK (hop c timer 5 4)
      (readX5 _ _ (stageReg c k (j+5) .x5 (by decide) _ k5))
      (readX6 _ _ (stageReg c k (j+5) .x6 (by decide) _ k6))
    have pref := join head (join e4.1 e5.1)
    have hm (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (x5 : reg ≠ .x5)
        (x6 : reg ≠ .x6) (x11 : reg ≠ .x11) : m.regs.get? reg = s.regs.get? reg := by
      simp (disch := assumption) only [m,k,branchState,doneReg,staged,read_put_other]
      exact preserves reg pc next x5 x6 x11
    have sumEq : checkedAdd interval now = some total := by
      unfold checkedAdd
      rw [if_neg overflow]
    by_cases same : total = disabled
    · have no : take = false := by simp [take,branchResult,same]
      have pcM : m.regs.get? .PC = some (address c.base (timer.point 6)) :=
        (fallPc c k _ _ no).trans (congrArg (fun n => some (address c.base n)) (following timer 5))
      obtain ⟨t, suffix, frameT, mem, pcT, value, kept⟩ := clamp_equal c e m timer e5.2 pcM
      have keeps (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
          (x5 : reg ≠ .x5) (x6 : reg ≠ .x6) (x11 : reg ≠ .x11) :
          t.regs.get? reg = s.regs.get? reg :=
        (kept reg pc next x5).trans (hm reg pc next x5 x6 x11)
      refine ⟨t, ?_, frameT, mem, pcT, ?_, ?_, keeps .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        keeps .x13 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · unfold Timer.sumTrace
        rw [show checkedAdd interval (inputs c).clockUs = some total from sumEq]
        simp only [if_pos same]
        simpa only [List.append_assoc] using join pref suffix
      · rw [show checkedAdd interval (inputs c).clockUs = some total from sumEq]
        simp only [reserveDisabled,if_pos same]
        exact value
      · exact (keeps .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
    · have yes : take = true := by simp [take,branchResult,same]
      have pcM : m.regs.get? .PC = some (address c.base (timer.point 9)) := takenPc c k _ _ yes
      have m5 : m.regs.get? .x5 = some total :=
        (branchReg c k _ _ _ .x5 (by decide) (by decide)).trans k5
      refine ⟨m, ?_, e5.2, rfl, pcM, ?_, ?_, hm .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        hm .x13 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · unfold Timer.sumTrace
        rw [show checkedAdd interval (inputs c).clockUs = some total from sumEq]
        simp only [if_neg same,List.append_nil]
        exact pref
      · rw [show checkedAdd interval (inputs c).clockUs = some total from sumEq]
        simp only [reserveDisabled,if_neg same]
        exact m5
      · exact (hm .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp

end Quic.IdleReset.RISCV64
