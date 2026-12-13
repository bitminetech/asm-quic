import Proofs.QuicStreamReadX86Capacity

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def outerExtent (s : Cpu) : Val := s.mem.readSize .q s.regs.rcx
def inputOffset (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx
def queueEnd (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 96)
def queueStart (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 88)
def queueLink (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 72)
def available (s : Cpu) : Val := queueEnd s - inputOffset s
def skipBytes (s : Cpu) : Val := inputOffset s - queueStart s
def queued (s : Cpu) : Val := available s + skipBytes s
def dst (base : Address) (s : Cpu) : Cpu :=
  add base 10 s .r8 (s.regs.rax)
def offset (base : Address) (s : Cpu) : Cpu :=
  put base 11 (dst base s) .r10 (inputOffset s)
def extent (base : Address) (s : Cpu) : Cpu :=
  put base 12 (offset base s) .rcx (outerExtent s)
def limit (base : Address) (s : Cpu) : Cpu :=
  put base 13 (extent base s) .rax (queueEnd s)
def limitReg (base : Address) (s : Cpu) : Cpu :=
  put base 14 (limit base s) .rdx ((limit base s).regs.rax)
def limitTest (base : Address) (s : Cpu) : Cpu :=
  shift62 base 15 (limitReg base s) .rdx
def checkLimit (base : Address) (s : Cpu) : Cpu :=
  toSite base 16 (limitTest base s)
def availableReg (base : Address) (s : Cpu) : Cpu :=
  sub base 17 (checkLimit base s) .rax ((checkLimit base s).regs.r10)
def checkAvailable (base : Address) (s : Cpu) : Cpu :=
  toSite base 18 (availableReg base s)
def countTest (base : Address) (s : Cpu) : Cpu :=
  setFlags base 19 (checkAvailable base s) (Flags.sub .q ((checkAvailable base s).regs.rax) ((checkAvailable base s).regs.r9) (checkAvailable base s).flags)
def checkCount (base : Address) (s : Cpu) : Cpu :=
  toSite base 20 (countTest base s)
def skipReg (base : Address) (s : Cpu) : Cpu :=
  sub base 21 (checkCount base s) .r10 (queueStart s)
def checkSkip (base : Address) (s : Cpu) : Cpu :=
  toSite base 22 (skipReg base s)
def queuedReg (base : Address) (s : Cpu) : Cpu :=
  add base 23 (checkSkip base s) .rax ((checkSkip base s).regs.r10)
def queuedTest (base : Address) (s : Cpu) : Cpu :=
  setFlags base 24 (queuedReg base s) (Flags.sub .q ((queuedReg base s).regs.rcx) ((queuedReg base s).regs.rax) (queuedReg base s).flags)
def checkQueued (base : Address) (s : Cpu) : Cpu :=
  toSite base 25 (queuedTest base s)
def extentReg (base : Address) (s : Cpu) : Cpu :=
  sub base 26 (checkQueued base s) .rcx (16)
def checkExtent (base : Address) (s : Cpu) : Cpu :=
  toSite base 27 (extentReg base s)
def head (base : Address) (s : Cpu) : Cpu :=
  put base 28 (checkExtent base s) .r11 (queueLink s)
def cursor (base : Address) (s : Cpu) : Cpu :=
  put base 29 (head base s) .rdi ((head base s).regs.rax)
def afterSetup (base : Address) (s : Cpu) : Cpu :=
  if queueEnd s >>> 62 ≠ 0#64 then toSite base 65 (limitTest base s)
  else if queueEnd s < inputOffset s then toSite base 65 (availableReg base s)
  else if available s < s.regs.r9 then toSite base 65 (countTest base s)
  else if inputOffset s < queueStart s then toSite base 65 (skipReg base s)
  else if outerExtent s < queued s then toSite base 65 (queuedTest base s)
  else if outerExtent s < 16#64 then toSite base 65 (extentReg base s)
  else cursor base s

def setupTrace (base : Address) (s : Cpu) : List Access :=
  [idle base 9 3, readAt base 10 3 (s.regs.rdx), readAt base 11 3 (s.regs.rcx), readAt base 12 4 (s.regs.rdi + 96), idle base 13 3, idle base 14 4, idle base 15 6] ++
  if queueEnd s >>> 62 ≠ 0#64 then [] else
  [idle base 16 3, idle base 17 6] ++
  if queueEnd s < inputOffset s then [] else
  [idle base 18 3, idle base 19 6] ++
  if available s < s.regs.r9 then [] else
  [readAt base 20 4 (s.regs.rdi + 88), idle base 21 6] ++
  if inputOffset s < queueStart s then [] else
  [idle base 22 3, idle base 23 3, idle base 24 2] ++
  if outerExtent s < queued s then [] else
  [idle base 25 4, idle base 26 2] ++
  if outerExtent s < 16#64 then [] else
  [readAt base 27 4 (s.regs.rdi + 72), idle base 28 3]

theorem setupWalk {base resume : Address} {s : State} (ready : Ready base resume s)
    (pc : s.cpu.rip = site base 9) :
    Walk base resume (setupTrace base s.cpu) s {s with cpu := afterSetup base s.cpu} := by
  unfold setupTrace afterSetup
  have w9 : Walk base resume [idle base 9 3] s
      {s with cpu := dst base s.cpu} := by
    have w := stepAddQ (i := 9) (by decide) .r8 (.reg .rax) 3
      rfl rfl rfl ready pc (by decide)
    simpa [pc, observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, dst,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let dstState := {s with cpu := dst base s.cpu}
  have r10 : Ready base resume dstState := ready.replaceCpu _ rfl ready.live
  have w10 : Walk base resume [readAt base 10 3 (s.cpu.regs.rdx)] dstState
      {s with cpu := offset base s.cpu} := by
    have w := stepMov (i := 10) (by decide) .r10 (.mem {base := some .rdx, disp := 0}) 3
      rfl rfl rfl r10 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, dstState, dst, offset,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let offsetState := {s with cpu := offset base s.cpu}
  have r11 : Ready base resume offsetState := ready.replaceCpu _ rfl ready.live
  have w11 : Walk base resume [readAt base 11 3 (s.cpu.regs.rcx)] offsetState
      {s with cpu := extent base s.cpu} := by
    have w := stepMov (i := 11) (by decide) .rcx (.mem {base := some .rcx, disp := 0}) 3
      rfl rfl rfl r11 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, offsetState, dst, offset, extent,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let extentState := {s with cpu := extent base s.cpu}
  have r12 : Ready base resume extentState := ready.replaceCpu _ rfl ready.live
  have w12 : Walk base resume [readAt base 12 4 (s.cpu.regs.rdi + 96)] extentState
      {s with cpu := limit base s.cpu} := by
    have w := stepMov (i := 12) (by decide) .rax (.mem {base := some .rdi, disp := 96}) 4
      rfl rfl rfl r12 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, extentState, dst, offset, extent, limit,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let limitState := {s with cpu := limit base s.cpu}
  have r13 : Ready base resume limitState := ready.replaceCpu _ rfl ready.live
  have w13 : Walk base resume [idle base 13 3] limitState
      {s with cpu := limitReg base s.cpu} := by
    have w := stepMov (i := 13) (by decide) .rdx (.reg .rax) 3
      rfl rfl rfl r13 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, limitState, dst, offset, extent, limit, limitReg,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let limitRegState := {s with cpu := limitReg base s.cpu}
  have r14 : Ready base resume limitRegState := ready.replaceCpu _ rfl ready.live
  have w14 : Walk base resume [idle base 14 4] limitRegState
      {s with cpu := limitTest base s.cpu} := by
    exact stepShift62 (i := 14) (by decide) .rdx 4 rfl r14 rfl (by decide)
  let limitTestState := {s with cpu := limitTest base s.cpu}
  have r15 : Ready base resume limitTestState := ready.replaceCpu _ rfl ready.live
  have condition15 : Cc.eval .ne limitTestState.cpu.flags = decide (queueEnd s.cpu >>> 62 ≠ 0#64) := by
    change (!(Flags.shiftFlags .shr .q _ (queueEnd s.cpu >>> 62) 62 _ _ _ _).zf) = _
    apply Bool.eq_iff_iff.mpr
    unfold Flags.shiftFlags
    simp [Flags.fromResult, Value.isZero, Value.trunc_q, beq_iff_eq]
  have w15 := stepChoose (i := 15) (j := 65) (by decide) (by decide) .ne 157 6
    rfl r15 rfl (by decide) (by decide) _ condition15
  by_cases bad15 : queueEnd s.cpu >>> 62 ≠ 0#64
  · simp only [if_pos bad15] at w15 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append w15))))))
  simp only [if_neg bad15] at w15 ⊢
  let checkLimitState := {s with cpu := checkLimit base s.cpu}
  have r16 : Ready base resume checkLimitState := ready.replaceCpu _ rfl ready.live
  have w16 : Walk base resume [idle base 16 3] checkLimitState
      {s with cpu := availableReg base s.cpu} := by
    have w := stepSubQ (i := 16) (by decide) .rax (.reg .r10) 3
      rfl rfl rfl r16 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, checkLimitState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let availableRegState := {s with cpu := availableReg base s.cpu}
  have r17 : Ready base resume availableRegState := ready.replaceCpu _ rfl ready.live
  have condition17 : Cc.eval .b availableRegState.cpu.flags = decide (queueEnd s.cpu < inputOffset s.cpu) := by
    exact belowQ _ _ _
  have w17 := stepChoose (i := 17) (j := 65) (by decide) (by decide) .b 148 6
    rfl r17 rfl (by decide) (by decide) _ condition17
  by_cases bad17 : queueEnd s.cpu < inputOffset s.cpu
  · simp only [if_pos bad17] at w17 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append w17))))))))
  simp only [if_neg bad17] at w17 ⊢
  let checkAvailableState := {s with cpu := checkAvailable base s.cpu}
  have r18 : Ready base resume checkAvailableState := ready.replaceCpu _ rfl ready.live
  have w18 : Walk base resume [idle base 18 3] checkAvailableState
      {s with cpu := countTest base s.cpu} := by
    exact stepCmpQ (i := 18) (by decide) .rax .r9 3 rfl r18 rfl (by decide)
  let countTestState := {s with cpu := countTest base s.cpu}
  have r19 : Ready base resume countTestState := ready.replaceCpu _ rfl ready.live
  have condition19 : Cc.eval .b countTestState.cpu.flags = decide (available s.cpu < s.cpu.regs.r9) := by
    exact belowQ _ _ _
  have w19 := stepChoose (i := 19) (j := 65) (by decide) (by decide) .b 139 6
    rfl r19 rfl (by decide) (by decide) _ condition19
  by_cases bad19 : available s.cpu < s.cpu.regs.r9
  · simp only [if_pos bad19] at w19 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append w19))))))))))
  simp only [if_neg bad19] at w19 ⊢
  let checkCountState := {s with cpu := checkCount base s.cpu}
  have r20 : Ready base resume checkCountState := ready.replaceCpu _ rfl ready.live
  have w20 : Walk base resume [readAt base 20 4 (s.cpu.regs.rdi + 88)] checkCountState
      {s with cpu := skipReg base s.cpu} := by
    have w := stepSubQ (i := 20) (by decide) .r10 (.mem {base := some .rdi, disp := 88}) 4
      rfl rfl rfl r20 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, checkCountState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg, checkAvailable, countTest, checkCount, skipReg,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let skipRegState := {s with cpu := skipReg base s.cpu}
  have r21 : Ready base resume skipRegState := ready.replaceCpu _ rfl ready.live
  have condition21 : Cc.eval .b skipRegState.cpu.flags = decide (inputOffset s.cpu < queueStart s.cpu) := by
    exact belowQ _ _ _
  have w21 := stepChoose (i := 21) (j := 65) (by decide) (by decide) .b 129 6
    rfl r21 rfl (by decide) (by decide) _ condition21
  by_cases bad21 : inputOffset s.cpu < queueStart s.cpu
  · simp only [if_pos bad21] at w21 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append (w19.append (w20.append w21))))))))))))
  simp only [if_neg bad21] at w21 ⊢
  let checkSkipState := {s with cpu := checkSkip base s.cpu}
  have r22 : Ready base resume checkSkipState := ready.replaceCpu _ rfl ready.live
  have w22 : Walk base resume [idle base 22 3] checkSkipState
      {s with cpu := queuedReg base s.cpu} := by
    have w := stepAddQ (i := 22) (by decide) .rax (.reg .r10) 3
      rfl rfl rfl r22 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, checkSkipState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg, checkAvailable, countTest, checkCount, skipReg, checkSkip, queuedReg,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let queuedRegState := {s with cpu := queuedReg base s.cpu}
  have r23 : Ready base resume queuedRegState := ready.replaceCpu _ rfl ready.live
  have w23 : Walk base resume [idle base 23 3] queuedRegState
      {s with cpu := queuedTest base s.cpu} := by
    exact stepCmpQ (i := 23) (by decide) .rcx .rax 3 rfl r23 rfl (by decide)
  let queuedTestState := {s with cpu := queuedTest base s.cpu}
  have r24 : Ready base resume queuedTestState := ready.replaceCpu _ rfl ready.live
  have condition24 : Cc.eval .b queuedTestState.cpu.flags = decide (outerExtent s.cpu < queued s.cpu) := by
    exact belowQ _ _ _
  have w24 := stepChoose (i := 24) (j := 65) (by decide) (by decide) .b 121 2
    rfl r24 rfl (by decide) (by decide) _ condition24
  by_cases bad24 : outerExtent s.cpu < queued s.cpu
  · simp only [if_pos bad24] at w24 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append (w19.append (w20.append (w21.append (w22.append (w23.append w24)))))))))))))))
  simp only [if_neg bad24] at w24 ⊢
  let checkQueuedState := {s with cpu := checkQueued base s.cpu}
  have r25 : Ready base resume checkQueuedState := ready.replaceCpu _ rfl ready.live
  have w25 : Walk base resume [idle base 25 4] checkQueuedState
      {s with cpu := extentReg base s.cpu} := by
    have w := stepSubQ (i := 25) (by decide) .rcx (.imm 16) 4
      rfl rfl rfl r25 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, checkQueuedState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg, checkAvailable, countTest, checkCount, skipReg, checkSkip, queuedReg, queuedTest, checkQueued, extentReg,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let extentRegState := {s with cpu := extentReg base s.cpu}
  have r26 : Ready base resume extentRegState := ready.replaceCpu _ rfl ready.live
  have condition26 : Cc.eval .b extentRegState.cpu.flags = decide (outerExtent s.cpu < 16#64) := by
    exact belowQ _ _ _
  have w26 := stepChoose (i := 26) (j := 65) (by decide) (by decide) .b 115 2
    rfl r26 rfl (by decide) (by decide) _ condition26
  by_cases bad26 : outerExtent s.cpu < 16#64
  · simp only [if_pos bad26] at w26 ⊢
    exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append (w19.append (w20.append (w21.append (w22.append (w23.append (w24.append (w25.append w26)))))))))))))))))
  simp only [if_neg bad26] at w26 ⊢
  let checkExtentState := {s with cpu := checkExtent base s.cpu}
  have r27 : Ready base resume checkExtentState := ready.replaceCpu _ rfl ready.live
  have w27 : Walk base resume [readAt base 27 4 (s.cpu.regs.rdi + 72)] checkExtentState
      {s with cpu := head base s.cpu} := by
    have w := stepMov (i := 27) (by decide) .r11 (.mem {base := some .rdi, disp := 72}) 4
      rfl rfl rfl r27 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, checkExtentState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg, checkAvailable, countTest, checkCount, skipReg, checkSkip, queuedReg, queuedTest, checkQueued, extentReg, checkExtent, head,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  let headState := {s with cpu := head base s.cpu}
  have r28 : Ready base resume headState := ready.replaceCpu _ rfl ready.live
  have w28 : Walk base resume [idle base 28 3] headState
      {s with cpu := cursor base s.cpu} := by
    have w := stepMov (i := 28) (by decide) .rdi (.reg .rax) 3
      rfl rfl rfl r28 rfl (by decide)
    simpa [observe, readAt, idle, regQ, immQ, regMemQ, Ea.addr, Ea.offset,
      Regs.get, Regs.set, put, toSite, setFlags, add, sub, shift62, headState, dst, offset, extent, limit, limitReg, limitTest, checkLimit, availableReg, checkAvailable, countTest, checkCount, skipReg, checkSkip, queuedReg, queuedTest, checkQueued, extentReg, checkExtent, head, cursor,
      outerExtent, inputOffset, queueEnd, queueStart, queueLink] using w
  exact (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append (w19.append (w20.append (w21.append (w22.append (w23.append (w24.append (w25.append (w26.append (w27.append w28)))))))))))))))))))

end Quic.StreamRead.X86_64
