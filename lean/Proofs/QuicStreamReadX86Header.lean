import Proofs.QuicStreamReadX86Steps

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def chunkAddress (s : Cpu) : Val := s.regs.rsi + s.regs.r11
def chunkLength (s : Cpu) : Val := s.mem.readSize .q (chunkAddress s + 8)
def nextChunk (s : Cpu) : Val := s.mem.readSize .q (chunkAddress s)


def headerNull (base : Address) (s : Cpu) : Cpu :=
  testWord base 30 s s.regs.r11 s.regs.r11

def headerNonNull (base : Address) (s : Cpu) : Cpu :=
  toSite base 31 (headerNull base s)

def headerAlignment (base : Address) (s : Cpu) : Cpu :=
  testWord base 32 (headerNonNull base s) (headerNonNull base s).regs.r11 7

def headerAligned (base : Address) (s : Cpu) : Cpu :=
  toSite base 33 (headerAlignment base s)

def headerLimit (base : Address) (s : Cpu) : Cpu :=
  put base 34 (headerAligned base s) .rax (headerAligned base s).regs.rcx

def headerSlack (base : Address) (s : Cpu) : Cpu :=
  sub base 35 (headerLimit base s) .rax (headerLimit base s).regs.r11

def headerInRange (base : Address) (s : Cpu) : Cpu :=
  toSite base 36 (headerSlack base s)

def headerLength (base : Address) (s : Cpu) : Cpu :=
  put base 37 (headerInRange base s) .rdx (chunkLength s)

def headerLengthTest (base : Address) (s : Cpu) : Cpu :=
  testWord base 38 (headerLength base s) (headerLength base s).regs.rdx (headerLength base s).regs.rdx

def headerPositive (base : Address) (s : Cpu) : Cpu :=
  toSite base 39 (headerLengthTest base s)

def headerPayloadTest (base : Address) (s : Cpu) : Cpu :=
  setFlags base 40 (headerPositive base s) (Flags.sub .q (headerPositive base s).regs.rax (headerPositive base s).regs.rdx (headerPositive base s).flags)

def headerPayloadFits (base : Address) (s : Cpu) : Cpu :=
  toSite base 41 (headerPayloadTest base s)

def headerBudget (base : Address) (s : Cpu) : Cpu :=
  sub base 42 (headerPayloadFits base s) .rdi (headerPayloadFits base s).regs.rdx

def headerBudgetFits (base : Address) (s : Cpu) : Cpu :=
  toSite base 43 (headerBudget base s)

def headerSource (base : Address) (s : Cpu) : Cpu :=
  put base 44 (headerBudgetFits base s) .rax (chunkAddress s + 16)

def checkedHeader (base : Address) (s : Cpu) : Cpu :=
  put base 45 (headerSource base s) .r11 (nextChunk s)

def afterHeader (base : Address) (s : Cpu) : Cpu :=

  if s.regs.r11 = 0#64 then toSite base 63 (headerNull base s)

  else if s.regs.r11 &&& 7 ≠ 0#64 then toSite base 65 (headerAlignment base s)

  else if s.regs.rcx < s.regs.r11 then toSite base 65 (headerSlack base s)

  else if chunkLength s = 0#64 then toSite base 65 (headerLengthTest base s)

  else if s.regs.rcx - s.regs.r11 < chunkLength s then toSite base 65 (headerPayloadTest base s)

  else if s.regs.rdi < chunkLength s then toSite base 65 (headerBudget base s)

  else checkedHeader base s

def headerTrace (base : Address) (s : Cpu) : List Access :=

  [idle base 29 3, idle base 30 2] ++
  if s.regs.r11 = 0#64 then [] else

  [idle base 31 7, idle base 32 2] ++
  if s.regs.r11 &&& 7 ≠ 0#64 then [] else

  [idle base 33 3, idle base 34 3, idle base 35 2] ++
  if s.regs.rcx < s.regs.r11 then [] else

  [readAt base 36 5 (chunkAddress s + 8), idle base 37 3, idle base 38 2] ++
  if chunkLength s = 0#64 then [] else

  [idle base 39 3, idle base 40 2] ++
  if s.regs.rcx - s.regs.r11 < chunkLength s then [] else

  [idle base 41 3, idle base 42 2] ++
  if s.regs.rdi < chunkLength s then [] else

  [idle base 43 5, readAt base 44 4 (chunkAddress s)]

private theorem headerEaOffset (s : Cpu) (pc : Address) (disp : Val) :
    ({base := some .rsi, index := some .r11, disp := disp} : Ea).offset s pc =
      chunkAddress s + disp := by
  simp [Ea.offset, chunkAddress, Regs.get, Scale.toVal]

private theorem headerEaAddr (s : Cpu) (pc : Address) (disp : Val) :
    ({base := some .rsi, index := some .r11, disp := disp} : Ea).addr s pc =
      chunkAddress s + disp := by
  simp [Ea.addr, headerEaOffset]

private theorem loadNext {base stop : Address} {s : State}
    (ready : Ready base stop s) (here : s.cpu.rip = site base 44) :
    Walk base stop [readAt base 44 4 (chunkAddress s.cpu)] s
      {s with cpu := put base 45 s.cpu .r11 (nextChunk s.cpu)} := by
  have w := stepMov (i := 44) (by decide) .r11
    (.mem {base := some .rsi, index := some .r11, disp := 0}) 4
    rfl rfl rfl ready here (by decide)
  let ea : Ea := {base := some .rsi, index := some .r11, disp := 0}
  have reads : observe ⟨.mov .q (.reg .r11) (.mem ea), 4⟩ s.cpu =
      readAt base 44 4 (chunkAddress s.cpu) := by
    simp [ea, observe, readAt, here, headerEaAddr, headerEaOffset]
  have val : s.cpu.readOperand .q (site base 45) (.mem ea) = nextChunk s.cpu := by
    simp [ea, nextChunk, regMemQ, headerEaAddr, headerEaOffset]
  change Walk base stop [observe ⟨.mov .q (.reg .r11) (.mem ea), 4⟩ s.cpu] s
    {s with cpu := put base 45 s.cpu .r11 (s.cpu.readOperand .q (site base 45) (.mem ea))} at w
  rw [reads, val] at w
  exact w

theorem headerWalk {base stop : Address} {s : State} (ready : Ready base stop s)
    (pc : s.cpu.rip = site base 29) :
    Walk base stop (headerTrace base s.cpu) s {s with cpu := afterHeader base s.cpu} := by
  unfold headerTrace afterHeader
  have w29 : Walk base stop [idle base 29 3] s
      {s with cpu := headerNull base s.cpu} := by
    have w := stepTestQ (i := 29) (by decide) .r11 (.reg .r11) 3
      rfl rfl rfl ready pc (by decide)
    rw [regQ] at w
    simpa only [observe, pc] using w
  let headerNullState := {s with cpu := headerNull base s.cpu}
  have r30 : Ready base stop headerNullState := ready.replaceCpu _ rfl ready.live
  have branch30 : Cc.eval .e headerNullState.cpu.flags = decide (s.cpu.regs.r11 = 0#64) := by
    change ((Flags.logic .q (s.cpu.regs.r11 &&& s.cpu.regs.r11) _ _).zf) = _
    rw [logicalZero]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have w30 := stepChoose (i := 30) (j := 63) (by decide) (by decide) .e 98 2
    rfl r30 rfl (by decide) (by decide) _ branch30
  by_cases bad30 : s.cpu.regs.r11 = 0#64
  · simp only [if_pos bad30] at w30 ⊢
    exact w29.append (w30)
  simp only [if_neg bad30] at w30 ⊢
  let headerNonNullState := {s with cpu := headerNonNull base s.cpu}
  have r31 : Ready base stop headerNonNullState := ready.replaceCpu _ rfl ready.live
  have w31 : Walk base stop [idle base 31 7] headerNonNullState
      {s with cpu := headerAlignment base s.cpu} := by
    have w := stepTestQ (i := 31) (by decide) .r11 (.imm 7) 7
      rfl rfl rfl r31 rfl (by decide)
    rw [immQ] at w
    exact w
  let headerAlignmentState := {s with cpu := headerAlignment base s.cpu}
  have r32 : Ready base stop headerAlignmentState := ready.replaceCpu _ rfl ready.live
  have branch32 : Cc.eval .ne headerAlignmentState.cpu.flags = decide (s.cpu.regs.r11 &&& 7 ≠ 0#64) := by
    change (!(Flags.logic .q (s.cpu.regs.r11 &&& 7) _ _).zf) = _
    rw [logicalZero]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have w32 := stepChoose (i := 32) (j := 65) (by decide) (by decide) .ne 94 2
    rfl r32 rfl (by decide) (by decide) _ branch32
  by_cases bad32 : s.cpu.regs.r11 &&& 7 ≠ 0#64
  · simp only [if_pos bad32] at w32 ⊢
    exact w29.append (w30.append (w31.append (w32)))
  simp only [if_neg bad32] at w32 ⊢
  let headerAlignedState := {s with cpu := headerAligned base s.cpu}
  have r33 : Ready base stop headerAlignedState := ready.replaceCpu _ rfl ready.live
  have w33 : Walk base stop [idle base 33 3] headerAlignedState
      {s with cpu := headerLimit base s.cpu} := by
    have w := stepMov (i := 33) (by decide) .rax (.reg .rcx) 3
      rfl rfl rfl r33 rfl (by decide)
    rw [regQ] at w
    exact w
  let headerLimitState := {s with cpu := headerLimit base s.cpu}
  have r34 : Ready base stop headerLimitState := ready.replaceCpu _ rfl ready.live
  have w34 : Walk base stop [idle base 34 3] headerLimitState
      {s with cpu := headerSlack base s.cpu} := by
    have w := stepSubQ (i := 34) (by decide) .rax (.reg .r11) 3
      rfl rfl rfl r34 rfl (by decide)
    rw [regQ] at w
    exact w
  let headerSlackState := {s with cpu := headerSlack base s.cpu}
  have r35 : Ready base stop headerSlackState := ready.replaceCpu _ rfl ready.live
  have branch35 : Cc.eval .b headerSlackState.cpu.flags = decide (s.cpu.regs.rcx < s.cpu.regs.r11) := by
    exact belowQ _ _ _
  have w35 := stepChoose (i := 35) (j := 65) (by decide) (by decide) .b 86 2
    rfl r35 rfl (by decide) (by decide) _ branch35
  by_cases bad35 : s.cpu.regs.rcx < s.cpu.regs.r11
  · simp only [if_pos bad35] at w35 ⊢
    exact w29.append (w30.append (w31.append (w32.append (w33.append (w34.append (w35))))))
  simp only [if_neg bad35] at w35 ⊢
  let headerInRangeState := {s with cpu := headerInRange base s.cpu}
  have r36 : Ready base stop headerInRangeState := ready.replaceCpu _ rfl ready.live
  have w36 : Walk base stop [readAt base 36 5 (chunkAddress s.cpu + 8)] headerInRangeState
      {s with cpu := headerLength base s.cpu} := by
    have w := stepMov (i := 36) (by decide) .rdx (.mem {base := some .rsi, index := some .r11, disp := 8}) 5
      rfl rfl rfl r36 rfl (by decide)
    simp only [regMemQ, observe, headerEaAddr, BitVec.add_zero] at w
    exact w
  let headerLengthState := {s with cpu := headerLength base s.cpu}
  have r37 : Ready base stop headerLengthState := ready.replaceCpu _ rfl ready.live
  have w37 : Walk base stop [idle base 37 3] headerLengthState
      {s with cpu := headerLengthTest base s.cpu} := by
    have w := stepTestQ (i := 37) (by decide) .rdx (.reg .rdx) 3
      rfl rfl rfl r37 rfl (by decide)
    rw [regQ] at w
    exact w
  let headerLengthTestState := {s with cpu := headerLengthTest base s.cpu}
  have r38 : Ready base stop headerLengthTestState := ready.replaceCpu _ rfl ready.live
  have branch38 : Cc.eval .e headerLengthTestState.cpu.flags = decide (chunkLength s.cpu = 0#64) := by
    change ((Flags.logic .q (chunkLength s.cpu &&& chunkLength s.cpu) _ _).zf) = _
    rw [logicalZero]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have w38 := stepChoose (i := 38) (j := 65) (by decide) (by decide) .e 76 2
    rfl r38 rfl (by decide) (by decide) _ branch38
  by_cases bad38 : chunkLength s.cpu = 0#64
  · simp only [if_pos bad38] at w38 ⊢
    exact w29.append (w30.append (w31.append (w32.append (w33.append (w34.append (w35.append (w36.append (w37.append (w38)))))))))
  simp only [if_neg bad38] at w38 ⊢
  let headerPositiveState := {s with cpu := headerPositive base s.cpu}
  have r39 : Ready base stop headerPositiveState := ready.replaceCpu _ rfl ready.live
  have w39 : Walk base stop [idle base 39 3] headerPositiveState
      {s with cpu := headerPayloadTest base s.cpu} := by
    have w := stepCmpQ (i := 39) (by decide) .rax .rdx 3
      rfl r39 rfl (by decide)
    exact w
  let headerPayloadTestState := {s with cpu := headerPayloadTest base s.cpu}
  have r40 : Ready base stop headerPayloadTestState := ready.replaceCpu _ rfl ready.live
  have branch40 : Cc.eval .b headerPayloadTestState.cpu.flags = decide (s.cpu.regs.rcx - s.cpu.regs.r11 < chunkLength s.cpu) := by
    exact belowQ _ _ _
  have w40 := stepChoose (i := 40) (j := 65) (by decide) (by decide) .b 71 2
    rfl r40 rfl (by decide) (by decide) _ branch40
  by_cases bad40 : s.cpu.regs.rcx - s.cpu.regs.r11 < chunkLength s.cpu
  · simp only [if_pos bad40] at w40 ⊢
    exact w29.append (w30.append (w31.append (w32.append (w33.append (w34.append (w35.append (w36.append (w37.append (w38.append (w39.append (w40)))))))))))
  simp only [if_neg bad40] at w40 ⊢
  let headerPayloadFitsState := {s with cpu := headerPayloadFits base s.cpu}
  have r41 : Ready base stop headerPayloadFitsState := ready.replaceCpu _ rfl ready.live
  have w41 : Walk base stop [idle base 41 3] headerPayloadFitsState
      {s with cpu := headerBudget base s.cpu} := by
    have w := stepSubQ (i := 41) (by decide) .rdi (.reg .rdx) 3
      rfl rfl rfl r41 rfl (by decide)
    rw [regQ] at w
    exact w
  let headerBudgetState := {s with cpu := headerBudget base s.cpu}
  have r42 : Ready base stop headerBudgetState := ready.replaceCpu _ rfl ready.live
  have branch42 : Cc.eval .b headerBudgetState.cpu.flags = decide (s.cpu.regs.rdi < chunkLength s.cpu) := by
    exact belowQ _ _ _
  have w42 := stepChoose (i := 42) (j := 65) (by decide) (by decide) .b 66 2
    rfl r42 rfl (by decide) (by decide) _ branch42
  by_cases bad42 : s.cpu.regs.rdi < chunkLength s.cpu
  · simp only [if_pos bad42] at w42 ⊢
    exact w29.append (w30.append (w31.append (w32.append (w33.append (w34.append (w35.append (w36.append (w37.append (w38.append (w39.append (w40.append (w41.append (w42)))))))))))))
  simp only [if_neg bad42] at w42 ⊢
  let headerBudgetFitsState := {s with cpu := headerBudgetFits base s.cpu}
  have r43 : Ready base stop headerBudgetFitsState := ready.replaceCpu _ rfl ready.live
  have w43 : Walk base stop [idle base 43 5] headerBudgetFitsState
      {s with cpu := headerSource base s.cpu} := by
    have w := stepLea (i := 43) (by decide) .rax {base := some .rsi, index := some .r11, disp := 16} 5
      rfl rfl r43 rfl (by decide)
    rw [headerEaOffset] at w
    exact w
  let headerSourceState := {s with cpu := headerSource base s.cpu}
  have r44 : Ready base stop headerSourceState := ready.replaceCpu _ rfl ready.live
  have w44 : Walk base stop [readAt base 44 4 (chunkAddress s.cpu)] headerSourceState
      {s with cpu := checkedHeader base s.cpu} := by
    exact loadNext r44 rfl
  exact w29.append (w30.append (w31.append (w32.append (w33.append (w34.append (w35.append (w36.append (w37.append (w38.append (w39.append (w40.append (w41.append (w42.append (w43.append (w44)))))))))))))))

end Quic.StreamRead.X86_64
