import Expected.QuicRangesRemoveX86Trace
import Expected.QuicRangesRemoveX86Exit
import Proofs.QuicRangesRemoveX86Iteration

namespace Quic.RangesRemove.X86_64
open X86

theorem ret (s : Cpu) (live : s.ms = none) (pc : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, pc, Value.writeView]

private theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .d (.reg .rcx), 2⟩ s =
      move (flagsAt s (Flags.dec .d (Value.trunc .d s.regs.rcx) s.flags) (s.rip+2)) .rcx (Value.trunc .d (Value.trunc .d s.regs.rcx-1)) (s.rip+2) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, Flags.subResult]
  rw [BitVec.and_assoc, BitVec.and_self]

private def clear (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask]

theorem retStore (s : Cpu) (p v : Val) (apart : StackByteApart s p) :
    (s.mem.writeSize .b p v).readSize .q s.regs.rsp = returnAddress s := by
  unfold returnAddress Mem.readSize Mem.writeSize
  apply Mem.readN_congr
  intro i hi
  apply writeN_other
  intro j hj
  have eq : j = 0 := by change j < 1 at hj; omega
  simpa [eq] using apart i hi

theorem keepImageByte (base p value : Val) (m : Mem) (h : HasImage base m)
    (apart : ByteApart base p) : HasImage base (m.writeSize .b p value) := by
  intro i hi
  unfold Mem.writeSize
  rw [writeN_other, h i hi]
  intro j hj
  have eq : j = 0 := by change j < 1 at hj; omega
  simpa [eq] using (apart i hi).symm

private theorem storeByte (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdi}) (.reg .rcx), 2⟩ s =
      memAt s (s.mem.writeSize .b s.regs.rdi (Value.trunc .b s.regs.rcx)) (s.rip + 2) := by
  simp [memAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset]
  rfl

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem exit_framed :
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 60) = true → canonical (returnAddress s) = true →
    s.regs.rcx.toNat ≤ (s.regs.rdx+1).toNat → ByteApart base s.regs.rdi →
    StackByteApart s s.regs.rdi →
    ∃ t, stableState t = stableState s ∧ Traced base (exitTrace base s.regs.rdi s.regs.rsp) s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = s.mem.writeSize .b s.regs.rdi (Value.trunc .b (Value.trunc .d (Value.trunc .d s.regs.rcx-1))) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rcx → r ≠ .r10 → t.regs.get r = s.regs.get r) := by
  intro base s image live pc canon dest done apart stackApart
  let i := s.regs.rdx+1
  let value := Value.trunc .d (Value.trunc .d s.regs.rcx-1)
  let p := s.regs.rdi
  let m := s.mem.writeSize .b p (Value.trunc .b value)
  let p1 := move s .r10 i (addr base 25)
  let p2 := flagsAt p1 (Flags.sub .q i s.regs.rcx s.flags) (addr base 28)
  let p3 := {p2 with rip := addr base 60}
  let p4 := move (flagsAt p3 (Flags.dec .d (Value.trunc .d s.regs.rcx) p3.flags) (addr base 62)) .rcx value (addr base 62)
  let p5 := memAt p4 m (addr base 64)
  let p6 := clear p5
  let t := {p6 with regs := {p6.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
  have image' := keepImageByte base p (Value.trunc .b value) s.mem image apart
  have p6Live : p6.ms = none := by
    simpa [p6, clear, Cpu.undefBit, p5, p4, p3, p2, p1, move, flagsAt, memAt] using live
  refine ⟨t, rfl, ?_, rfl, p6Live, rfl, rfl, rfl, ?_⟩
  · refine nextTraceAt 21 ⟨.lea .q .r10 {base := some .rdx, disp := 1}, 4⟩ image live pc (by decide)
      (by decide +kernel) (t := p1) rfl ?_ ?_
    · erw [lea s .r10 .rdx 1 4 live, pc]
      exact congrArg (move s .r10 i) (addr_add base 21 4)
    refine nextTraceAt 25 ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p2) rfl ?_ ?_
    · rw [cmp p1 .r10 .rcx 3 live]
      exact congrArg (flagsAt p1 (Flags.sub .q i s.regs.rcx s.flags)) (addr_add base 25 3)
    refine nextTraceAt 28 ⟨.jcc .ae 30, 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p3) rfl ?_ ?_
    · have cf : p2.flags.cf = false := by
        change (Flags.sub .q i s.regs.rcx s.flags).cf = false
        rw [carry]
        exact decide_eq_false (Nat.not_lt_of_ge done)
      have target : p2.rip + 2#64 + 30#64 = addr base 60 := by
        change addr base 28 + 2#64 + 30#64 = _
        unfold addr
        bv_omega
      simp [step, Cpu.stopped, show p2.ms = none from live, Op.lockIllegal, Cc.eval, cf,
        Cpu.setRipChecked, target, canon, p3]
    refine nextTraceAt 60 ⟨.un .dec .d (.reg .rcx), 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p4) rfl ?_ ?_
    · rw [decrement p3 live]
      change move (flagsAt p3 (Flags.dec .d (Value.trunc .d s.regs.rcx) p3.flags) (addr base 60+2)) .rcx value (addr base 60+2) = _
      rw [show addr base 60+2 = addr base 62 from addr_add base 60 2]
    refine nextTraceAt 62 ⟨.mov .b (.mem {base := some .rdi}) (.reg .rcx), 2⟩ image live rfl
      (by decide) (by decide +kernel) (t := p5) rfl ?_ ?_
    · rw [storeByte p4 live]
      exact congrArg (memAt p4 m) (addr_add base 62 2)
    refine nextTraceAt 64 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ image' live rfl (by decide)
      (by decide +kernel) (t := p6) rfl (clearStatus p5 live) ?_
    refine nextTraceAt 66 ⟨.ret, 1⟩ image' p6Live (addr_add base 64 2) (by decide)
      (by decide +kernel) (t := t) rfl ?_ (.nil _)
    have agree : p6.mem.readSize .q p6.regs.rsp = returnAddress s := retStore s p (Value.trunc .b value) stackApart
    rw [ret p6 p6Live (by rw [agree]; exact dest), agree]
    rfl
  · intro r h0 h1 h2 h3
    cases r <;> first | contradiction | rfl

theorem exit_traced : ExitTraceExpected := by
  intro base s image live pc canon dest done apart stackApart
  obtain ⟨t, _, rest⟩ := exit_framed base s image live pc canon dest done apart stackApart
  exact ⟨t, rest⟩

theorem exit : ExitExpected := by
  intro base s image live pc canon dest done apart stackApart
  obtain ⟨t, trace, rest⟩ := exit_traced base s image live pc canon dest done apart stackApart
  exact ⟨t, traced_steps trace, rest⟩

end Quic.RangesRemove.X86_64
