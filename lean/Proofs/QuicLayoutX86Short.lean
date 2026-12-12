import Proofs.QuicLayoutX86Fetch

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private def relativeLE (m : Mem) (a : Address) (n : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin n =>
    UInt8.ofBitVec (m.read (a + BitVec.ofNat 64 i.val)))

private theorem relativeLE_succ (m : Mem) (a : Address) (n : Nat) :
    relativeLE m a (n+1) = (m.read a).toNat + 256 * relativeLE m (a+1#64) n := by
  simp only [relativeLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, UInt8.toNat,
    Nat.add_zero, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  congr 2
  apply congrArg (List.foldr (fun (b : UInt8) acc => b.toBitVec.toNat + 256 * acc) 0)
  apply congrArg (List.ofFn ·)
  funext j
  rw [BitVec.ofNat_add]
  congr 2
  bv_omega

private theorem readN_le (m : Mem) (a : Address) (n : Nat) (limit : n ≤ 8) :
    relativeLE m a n = (m.readN a n).toNat ∧ (m.readN a n).toNat < 256^n := by
  induction n generalizing a with
  | zero => simp [relativeLE, EthLib.Base.ByteOrder.ofLE, Mem.readN]
  | succ n ih =>
    have tail := ih (a+1#64) (by omega)
    have small : (m.read a).toNat < 2^8 := (m.read a).isLt
    have limit' : 256^(n+1) ≤ 2^64 := by
      calc
        256^(n+1) ≤ 256^8 := Nat.pow_le_pow_right (by decide) limit
        _ = 2^64 := by decide
    have sub : (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat < 256^(n+1) := by
      rw [Nat.pow_succ]
      omega
    have form :
        (m.readN a (n+1)).toNat = (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat := by
      change (((m.readN (a+1#64) n) <<< (8 : Nat)) ||| (m.read a).setWidth 64).toNat = _
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
      have fit : (m.readN (a+1#64) n).toNat * 2^8 < 2^64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le sub limit')
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
    constructor
    · rw [relativeLE_succ, tail.1, form]
      omega
    · rw [form]
      exact sub

theorem readWord_at (s : Cpu) (a : Address) (i : Nat) :
    readWord (byteAt s a) i = (s.mem.readSize .q (a + BitVec.ofNat 64 i)).toNat := by
  change readWord (byteAt s a) i = (s.mem.readN (a + BitVec.ofNat 64 i) 8).toNat
  rw [← (readN_le s.mem (a + BitVec.ofNat 64 i) 8 (by decide)).1]
  unfold readWord relativeLE byteAt
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem cmp_mem_imm (s : Cpu) (base : GPR) (off imm : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some base, disp := off}) (.imm imm), len⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get base + off)) imm s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Value.trunc, Size.mask, show imm &&& 18446744073709551615#64 = imm from BitVec.and_allOnes]

private theorem carry (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

/-- The x86-64 insufficient-output path retires only four instructions. -/
theorem small_execution_effects {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (small : (key os load s).outputExtent < resultSize) :
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 4 ∧
      t.mem = s.mem ∧ t.regs.rax = 1 ∧ t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let base := load.actualEntry
  let amount := s.mem.readSize .q (s.regs.rsi + 8#64)
  have short : amount.toNat < 32 := by
    simp only [key, publicView, resultSize, readWord_at] at small
    exact small
  let a := (s.setFlags (Flags.sub .q amount 32#64 s.flags)).setRip (base + 5#64)
  let b := a.setRip (base + 356#64)
  let c := (b.setReg .d .rax 1#64).setRip (base + 361#64)
  let t := (c.setReg .q .rsp (s.regs.rsp + 8)).setRip (load.actualCall + 5)
  let cmpInstruction : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 5⟩
  let branchInstruction : Instr := ⟨.jcc .b 345, 6⟩
  let statusInstruction : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  let returnInstruction : Instr := ⟨.ret, 1⟩
  have e0 : step cmpInstruction s = a := by
    simp only [cmpInstruction, cmp_mem_imm _ _ _ _ _ h.running, h.pc]
    rfl
  have e1 : step branchInstruction a = b := by
    have taken : a.flags.cf = true := by
      simp only [a, Cpu.setRip, Cpu.setFlags, carry]
      exact decide_eq_true short
    have canonicalTarget : canonical (base + 356#64) = true := h.canonicalCode 356 (by decide)
    simp [branchInstruction, step, Cpu.stopped, a, b, h.running, Op.lockIllegal, Cc.eval, Cpu.setFlags,
      Cpu.setRip, Cpu.setRipChecked, canonicalTarget, carry, short, BitVec.add_assoc, BitVec.reduceAdd]
  have e2 : step statusInstruction b = c := by
    simp [statusInstruction, step, Cpu.stopped, h.running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Value.trunc, Size.mask, c, b, a, Cpu.setFlags, Cpu.setRip,
      BitVec.add_assoc, BitVec.reduceAdd]
  have e3 : step returnInstruction c = t := by
    have retCanonical : canonical (load.actualCall + 5#64) = true := h.link ▸ h.canonicalReturn
    simp [returnInstruction, step, Cpu.stopped, Cpu.setRip, Cpu.readMem, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, h.running, Op.lockIllegal, c, b, a, t, Cpu.setFlags,
      retCanonical, h.link, BitVec.and_allOnes]
  have f0 : fetch base s = some cmpInstruction := by
    rw [fetchAt (offset := 0) h.code (by simpa [base] using h.pc) (by decide)]
    decide +kernel
  have f1 : fetch base a = some branchInstruction := by
    rw [fetchAt (base := base) (s := a) (offset := 5) h.code rfl (by decide)]
    decide +kernel
  have f2 : fetch base b = some statusInstruction := by
    rw [fetchAt (base := base) (s := b) (offset := 356) h.code rfl (by decide)]
    decide +kernel
  have f3 : fetch base c = some returnInstruction := by
    rw [fetchAt (base := base) (s := c) (offset := 361) h.code rfl (by decide)]
    decide +kernel
  refine ⟨[observe s cmpInstruction, observe a branchInstruction, observe b statusInstruction,
    observe c returnInstruction], t, ?_, rfl, rfl, ?_, rfl, ?_, h.running, ?_, ?_⟩
  · apply Fetched.next h.running f0 (by simp [cmpInstruction])
    rw [e0]
    apply Fetched.next (show a.ms = none from h.running) f1 (by simp [branchInstruction])
    rw [e1]
    apply Fetched.next (show b.ms = none from h.running) f2 (by simp [statusInstruction])
    rw [e2, ← e3]
    exact Fetched.ret (show c.ms = none from h.running) f3 rfl
  · simp [t, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
      Value.writeView, Value.trunc, Size.mask]
  · simp [t, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
      Value.writeView, Value.trunc, Size.mask, BitVec.and_allOnes]
  · simp [t, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, nonvolatile]
  · simp [t, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, ambient, Flags.sub, Flags.fromResult]



/-- The x86-64 short config path reads only the extents and the return word. -/
theorem short_config_execution_effects {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (small : (key os load s).configExtent < configPrefix) :
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 6 ∧
      t.mem = s.mem ∧ t.regs.rax = 6 ∧ t.rip = load.actualCall + 5 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let base := load.actualEntry
  let outValue := s.mem.readSize .q (s.regs.rsi + 8#64)
  let inValue := s.mem.readSize .q s.regs.rsi
  have large : ¬outValue.toNat < 32 := by
    simp only [key, publicView, resultSize, readWord_at] at room
    exact Nat.not_lt_of_ge room
  have short : inValue.toNat < 192 := by
    simp only [key, publicView, configPrefix, readWord_at] at small
    simpa [inValue] using small
  let a := (s.setFlags (Flags.sub .q outValue 32#64 s.flags)).setRip (base + 5#64)
  let b := a.setRip (base + 11#64)
  let c := (b.setFlags (Flags.sub .q inValue 192#64 b.flags)).setRip (base + 18#64)
  let d := c.setRip (base + 362#64)
  let e := (d.setReg .d .rax 6#64).setRip (base + 367#64)
  let t := (e.setReg .q .rsp (s.regs.rsp + 8)).setRip (load.actualCall + 5)
  let cmpOut : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 5⟩
  let branchOut : Instr := ⟨.jcc .b 345, 6⟩
  let cmpIn : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  let branchIn : Instr := ⟨.jcc .b 338, 6⟩
  let setStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 6), 5⟩
  let ret : Instr := ⟨.ret, 1⟩
  have e0 : step cmpOut s = a := by
    simp only [cmpOut, cmp_mem_imm _ _ _ _ _ h.running, h.pc]
    rfl
  have e1 : step branchOut a = b := by
    simp [branchOut, step, Cpu.stopped, a, b, h.running, Op.lockIllegal, Cc.eval, Cpu.setFlags,
      Cpu.setRip, carry, large, BitVec.add_assoc, BitVec.reduceAdd]
  have e2 : step cmpIn b = c := by
    simp only [cmpIn, cmp_mem_imm _ _ _ _ _ (show b.ms = none from h.running)]
    simp [c, b, a, inValue, Regs.get, Cpu.setFlags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]
  have e3 : step branchIn c = d := by
    have canonicalTarget : canonical (base + 362#64) = true := h.canonicalCode 362 (by decide)
    simp [branchIn, step, Cpu.stopped, a, b, c, d, h.running, Op.lockIllegal, Cc.eval, Cpu.setFlags,
      Cpu.setRip, Cpu.setRipChecked, canonicalTarget, carry, short, BitVec.add_assoc, BitVec.reduceAdd]
  have e4 : step setStatus d = e := by
    simp [setStatus, step, Cpu.stopped, h.running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Value.trunc, Size.mask, a, b, c, d, e, Cpu.setFlags, Cpu.setRip,
      BitVec.add_assoc, BitVec.reduceAdd]
  have e5 : step ret e = t := by
    have retCanonical : canonical (load.actualCall + 5#64) = true := h.link ▸ h.canonicalReturn
    simp [ret, step, Cpu.stopped, Cpu.setRip, Cpu.readMem, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, h.running, Op.lockIllegal, a, b, c, d, e, t,
      Cpu.setFlags, retCanonical, h.link, BitVec.and_allOnes]
  have f0 : fetch base s = some cmpOut := by
    rw [fetchAt (offset := 0) h.code (by simpa [base] using h.pc) (by decide)]
    decide +kernel
  have f1 : fetch base a = some branchOut := by
    rw [fetchAt (base := base) (s := a) (offset := 5) h.code rfl (by decide)]
    decide +kernel
  have f2 : fetch base b = some cmpIn := by
    rw [fetchAt (base := base) (s := b) (offset := 11) h.code rfl (by decide)]
    decide +kernel
  have f3 : fetch base c = some branchIn := by
    rw [fetchAt (base := base) (s := c) (offset := 18) h.code rfl (by decide)]
    decide +kernel
  have f4 : fetch base d = some setStatus := by
    rw [fetchAt (base := base) (s := d) (offset := 362) h.code rfl (by decide)]
    decide +kernel
  have f5 : fetch base e = some ret := by
    rw [fetchAt (base := base) (s := e) (offset := 367) h.code rfl (by decide)]
    decide +kernel
  refine ⟨[observe s cmpOut, observe a branchOut, observe b cmpIn, observe c branchIn,
    observe d setStatus, observe e ret], t, ?_, rfl, rfl, ?_, rfl, ?_, h.running, ?_, ?_⟩
  · apply Fetched.next h.running f0 (by simp [cmpOut])
    rw [e0]
    apply Fetched.next (show a.ms = none from h.running) f1 (by simp [branchOut])
    rw [e1]
    apply Fetched.next (show b.ms = none from h.running) f2 (by simp [cmpIn])
    rw [e2]
    apply Fetched.next (show c.ms = none from h.running) f3 (by simp [branchIn])
    rw [e3]
    apply Fetched.next (show d.ms = none from h.running) f4 (by simp [setStatus])
    rw [e4, ← e5]
    exact Fetched.ret (show e.ms = none from h.running) f5 rfl
  · simp [t, e, d, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
      Value.writeView, Value.trunc, Size.mask]
  · simp [t, e, d, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
      Value.writeView, Value.trunc, Size.mask, BitVec.and_allOnes]
  · simp [t, e, d, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, nonvolatile]
  · simp [t, e, d, c, b, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, ambient, Flags.sub, Flags.fromResult]


theorem small_execution {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (small : (key os load s).outputExtent < resultSize) :
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 4 ∧
      t.mem = s.mem ∧ t.regs.rax = 1 ∧ t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 := by
  obtain ⟨trace, t, run, len, mem, status, pc, rsp, _⟩ := small_execution_effects h small
  exact ⟨trace, t, run, len, mem, status, pc, rsp⟩

theorem short_config_execution {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (small : (key os load s).configExtent < configPrefix) :
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 6 ∧
      t.mem = s.mem ∧ t.regs.rax = 6 ∧ t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 := by
  obtain ⟨trace, t, run, len, mem, status, pc, rsp, _⟩ := short_config_execution_effects h room small
  exact ⟨trace, t, run, len, mem, status, pc, rsp⟩

end Quic.Layout.X86_64
