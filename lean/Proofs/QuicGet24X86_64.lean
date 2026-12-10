import X86.Semantics

namespace Quic.Get24.X86_64

open X86

/-- First instruction of the x86-64 helper: `movzbl (%rdi), %eax`. -/
def loadFirst : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩

private theorem byte_mask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 255#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have bound := byte.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]

/-- The first modeled instruction reads the first byte and zero-extends it.
This is a partial instruction lemma, not the function-level `equal` theorem. -/
theorem loadFirst_rax (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).regs.rax = (s.mem.read s.regs.rdi).zeroExtend 64 := by
  simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]
  have bound := (s.mem.read s.regs.rdi).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change (s.mem.read s.regs.rdi).toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- The load advances RIP by its encoded length and leaves memory unchanged. -/
theorem loadFirst_control_memory (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).rip = s.rip + 3#64 ∧ (step loadFirst s).mem = s.mem := by
  constructor <;>
    simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
      Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
      Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

/-- The next instruction shifts the first byte into the high byte position. -/
def shiftFirst : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩

theorem shiftFirst_rax (s : Cpu) (live : s.ms = none) :
    (step shiftFirst s).regs.rax =
      ((s.regs.rax &&& 0xffffffff#64) <<< 16) &&& 0xffffffff#64 := by
  simp [shiftFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount]
  simp [BitVec.and_assoc]

theorem loadFirst_running (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).ms = none := by
  simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

/-- Composition of the first load and shift in the pinned x86 semantics. -/
theorem firstTwo_rax (s : Cpu) (live : s.ms = none) :
    (step shiftFirst (step loadFirst s)).regs.rax =
      (((s.mem.read s.regs.rdi).zeroExtend 64 &&& 0xffffffff#64) <<< 16) &&&
        0xffffffff#64 := by
  rw [shiftFirst_rax _ (loadFirst_running s live), loadFirst_rax s live]

/-- Third instruction: load the byte at input offset one into ECX. -/
def loadSecond : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩

theorem loadSecond_rcx (s : Cpu) (live : s.ms = none) :
    (step loadSecond s).regs.rcx = (s.mem.read (s.regs.rdi + 1)).zeroExtend 64 := by
  simp [loadSecond, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]
  have bound := (s.mem.read (s.regs.rdi + 1)).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change (s.mem.read (s.regs.rdi + 1)).toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem loadFirst_pointer (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).regs.rdi = s.regs.rdi := by
  simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

theorem shiftFirst_preserves (s : Cpu) (live : s.ms = none) :
    (step shiftFirst s).ms = none ∧ (step shiftFirst s).mem = s.mem ∧
      (step shiftFirst s).regs.rdi = s.regs.rdi := by
  simp [shiftFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount]

/-- The first three instructions also load the second byte from the original memory. -/
theorem firstThree_rcx (s : Cpu) (live : s.ms = none) :
    (step loadSecond (step shiftFirst (step loadFirst s))).regs.rcx =
      (s.mem.read (s.regs.rdi + 1)).zeroExtend 64 := by
  have h := shiftFirst_preserves (step loadFirst s) (loadFirst_running s live)
  rw [loadSecond_rcx _ h.1, h.2.1, h.2.2,
    (loadFirst_control_memory s live).2, loadFirst_pointer s live]

/-- Fourth instruction shifts the middle byte by eight bits. -/
def shiftSecond : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩

theorem shiftSecond_rcx (s : Cpu) (live : s.ms = none) :
    (step shiftSecond s).regs.rcx =
      ((s.regs.rcx &&& 0xffffffff#64) <<< 8) &&& 0xffffffff#64 := by
  simp [shiftSecond, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount]
  simp [BitVec.and_assoc]

theorem loadSecond_running (s : Cpu) (live : s.ms = none) :
    (step loadSecond s).ms = none := by
  simp [loadSecond, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

/-- The first four instructions put the middle byte in its position. -/
theorem firstFour_rcx (s : Cpu) (live : s.ms = none) :
    (step shiftSecond (step loadSecond (step shiftFirst (step loadFirst s)))).regs.rcx =
      (((s.mem.read (s.regs.rdi + 1)).zeroExtend 64 &&& 0xffffffff#64) <<< 8) &&&
        0xffffffff#64 := by
  have h := shiftFirst_preserves (step loadFirst s) (loadFirst_running s live)
  rw [shiftSecond_rcx _ (loadSecond_running _ h.1), firstThree_rcx s live]

def combineFirst : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩

theorem combineFirst_rax (s : Cpu) (live : s.ms = none) :
    (step combineFirst s).regs.rax =
      ((s.regs.rax &&& 0xffffffff#64) ||| (s.regs.rcx &&& 0xffffffff#64)) &&&
        0xffffffff#64 := by
  simp [combineFirst, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]
  simp [BitVec.and_assoc]

theorem loadSecond_preserves_rax (s : Cpu) (live : s.ms = none) :
    (step loadSecond s).regs.rax = s.regs.rax := by
  simp [loadSecond, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

theorem shiftSecond_preserves (s : Cpu) (live : s.ms = none) :
    (step shiftSecond s).ms = none ∧ (step shiftSecond s).regs.rax = s.regs.rax := by
  simp [shiftSecond, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount]

theorem firstFour_rax (s : Cpu) (live : s.ms = none) :
    (step shiftSecond (step loadSecond (step shiftFirst (step loadFirst s)))).regs.rax =
      (((s.mem.read s.regs.rdi).zeroExtend 64 &&& 0xffffffff#64) <<< 16) &&&
        0xffffffff#64 := by
  have h := shiftFirst_preserves (step loadFirst s) (loadFirst_running s live)
  rw [(shiftSecond_preserves _ (loadSecond_running _ h.1)).2,
    loadSecond_preserves_rax _ h.1, firstTwo_rax s live]

/-- The first five instructions combine the high and middle byte positions. -/
theorem firstFive_rax (s : Cpu) (live : s.ms = none) :
    (step combineFirst (step shiftSecond (step loadSecond
      (step shiftFirst (step loadFirst s))))).regs.rax =
      (((((s.mem.read s.regs.rdi).zeroExtend 64 &&& 0xffffffff#64) <<< 16) &&&
          0xffffffff#64 &&& 0xffffffff#64) |||
        ((((s.mem.read (s.regs.rdi + 1)).zeroExtend 64 &&& 0xffffffff#64) <<< 8) &&&
          0xffffffff#64 &&& 0xffffffff#64)) &&& 0xffffffff#64 := by
  have h := shiftFirst_preserves (step loadFirst s) (loadFirst_running s live)
  rw [combineFirst_rax _ (shiftSecond_preserves _ (loadSecond_running _ h.1)).1,
    firstFour_rax s live, firstFour_rcx s live]

def protectedState (s : Cpu) := (s.ms, s.mem, s.regs.rdi, s.regs.rsi, s.regs.rsp)

theorem firstFive_protectedState (s : Cpu) (live : s.ms = none) :
    protectedState (step combineFirst (step shiftSecond (step loadSecond
      (step shiftFirst (step loadFirst s))))) = protectedState s := by
  simp [protectedState, combineFirst, shiftSecond, loadSecond, shiftFirst, loadFirst,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask,
    Flags.shiftCount, Flags.logic, Flags.fromResult]

def loadThird : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩

theorem loadThird_rcx (s : Cpu) (live : s.ms = none) :
    (step loadThird s).regs.rcx = (s.mem.read (s.regs.rdi + 2)).zeroExtend 64 := by
  simp [loadThird, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]
  have bound := (s.mem.read (s.regs.rdi + 2)).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change (s.mem.read (s.regs.rdi + 2)).toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rfl

def firstFive (s : Cpu) : Cpu :=
  step combineFirst (step shiftSecond (step loadSecond (step shiftFirst (step loadFirst s))))

theorem firstFive_fields (s : Cpu) (live : s.ms = none) :
    (firstFive s).ms = none ∧ (firstFive s).mem = s.mem ∧
      (firstFive s).regs.rdi = s.regs.rdi ∧ (firstFive s).regs.rsi = s.regs.rsi ∧
      (firstFive s).regs.rsp = s.regs.rsp := by
  have h := firstFive_protectedState s live
  simp only [protectedState, Prod.mk.injEq] at h
  simp only [firstFive, h, live, and_self]

theorem firstSix_rcx (s : Cpu) (live : s.ms = none) :
    (step loadThird (firstFive s)).regs.rcx =
      (s.mem.read (s.regs.rdi + 2)).zeroExtend 64 := by
  have h := firstFive_fields s live
  rw [loadThird_rcx _ h.1, h.2.1, h.2.2.1]

theorem loadThird_preserves (s : Cpu) (live : s.ms = none) :
    (step loadThird s).ms = none ∧ (step loadThird s).regs.rax = s.regs.rax ∧
      protectedState (step loadThird s) = protectedState s := by
  simp [protectedState, loadThird, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.readMem, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN,
    Regs.get, Regs.set, Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes,
    byte_mask]

def firstSeven (s : Cpu) : Cpu := step combineFirst (step loadThird (firstFive s))

/-- The seven computation instructions combine all three original input bytes. -/
theorem firstSeven_rax (s : Cpu) (live : s.ms = none) :
    (firstSeven s).regs.rax =
      ((((((s.mem.read s.regs.rdi).zeroExtend 64 &&& 0xffffffff#64) <<< 16) &&&
          0xffffffff#64 &&& 0xffffffff#64) |||
        ((((s.mem.read (s.regs.rdi + 1)).zeroExtend 64 &&& 0xffffffff#64) <<< 8) &&&
          0xffffffff#64 &&& 0xffffffff#64)) &&& 0xffffffff#64 &&& 0xffffffff#64 |||
        ((s.mem.read (s.regs.rdi + 2)).zeroExtend 64 &&& 0xffffffff#64)) &&&
          0xffffffff#64 := by
  have h := firstFive_fields s live
  rw [firstSeven, combineFirst_rax _ (loadThird_preserves _ h.1).1,
    (loadThird_preserves _ h.1).2.1, firstSix_rcx s live, firstFive, firstFive_rax s live]

def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩

theorem storeOutput_effect (s : Cpu) (live : s.ms = none) :
    (step storeOutput s).mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
      (step storeOutput s).regs = s.regs ∧ (step storeOutput s).ms = none := by
  simp [storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [full]

theorem combineFirst_protectedState (s : Cpu) (live : s.ms = none) :
    protectedState (step combineFirst s) = protectedState s := by
  simp [protectedState, combineFirst, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, Flags.logic, Flags.fromResult]

theorem firstSeven_protectedState (s : Cpu) (live : s.ms = none) :
    protectedState (firstSeven s) = protectedState s := by
  have h := firstFive_fields s live
  rw [firstSeven, combineFirst_protectedState _ (loadThird_preserves _ h.1).1,
    (loadThird_preserves _ h.1).2.2, firstFive, firstFive_protectedState s live]

theorem firstSeven_fields (s : Cpu) (live : s.ms = none) :
    (firstSeven s).ms = none ∧ (firstSeven s).mem = s.mem ∧
      (firstSeven s).regs.rsi = s.regs.rsi ∧ (firstSeven s).regs.rsp = s.regs.rsp := by
  have h := firstSeven_protectedState s live
  simp only [protectedState, Prod.mk.injEq] at h
  simp only [h, live, and_self]

theorem firstEight_memory (s : Cpu) (live : s.ms = none) :
    (step storeOutput (firstSeven s)).mem =
      s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax := by
  have h := firstSeven_fields s live
  rw [(storeOutput_effect _ h.1).1, h.2.1, h.2.2.1]

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

theorem clearStatus_effect (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).regs = {s.regs with rax := 0} ∧
      (step clearStatus s).mem = s.mem ∧ (step clearStatus s).ms = none := by
  simp [clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    (step returnInstruction s).rip = s.mem.readSize .q s.regs.rsp ∧
      (step returnInstruction s).mem = s.mem ∧
      (step returnInstruction s).regs = {s.regs with rsp := s.regs.rsp + 8} ∧
      (step returnInstruction s).ms = none := by
  simp [returnInstruction, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

def callAfterStore (s : Cpu) : Cpu := step storeOutput (firstSeven s)
def callBeforeReturn (s : Cpu) : Cpu := step clearStatus (callAfterStore s)
def call (s : Cpu) : Cpu := step returnInstruction (callBeforeReturn s)

/-- Partial whole-call result in the pinned instruction semantics. The return target is
assumed canonical after the store; separation and the reference bridge remain to prove. -/
theorem call_effect (s : Cpu) (live : s.ms = none)
    (target : canonical ((s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax).readSize
      .q s.regs.rsp) = true) :
    (call s).mem = s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax ∧
      (call s).regs.rax = 0 ∧
      (call s).regs.rsp = s.regs.rsp + 8 ∧
      (call s).rip = (s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax).readSize
        .q s.regs.rsp ∧ (call s).ms = none := by
  have seven := firstSeven_fields s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have eightMem : (callAfterStore s).mem =
      s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax := firstEight_memory s live
  have eightRegs : (callAfterStore s).regs = (firstSeven s).regs := store.2.1
  have eightLive : (callAfterStore s).ms = none := store.2.2
  have clear := clearStatus_effect (callAfterStore s) eightLive
  have nineMem : (callBeforeReturn s).mem =
      s.mem.writeSize .q s.regs.rsi (firstSeven s).regs.rax := clear.2.1.trans eightMem
  have nineRegs : (callBeforeReturn s).regs = {(firstSeven s).regs with rax := 0} := by
    rw [callBeforeReturn, clear.1, eightRegs]
  have nineLive : (callBeforeReturn s).ms = none := clear.2.2
  have target' : canonical ((callBeforeReturn s).mem.readSize .q
      (callBeforeReturn s).regs.rsp) = true := by
    simpa [nineMem, nineRegs, seven.2.2.2] using target
  have ret := return_effect (callBeforeReturn s) nineLive target'
  simp only [call, ret.1, ret.2.1, ret.2.2.1, ret.2.2.2, nineMem, nineRegs,
    seven.2.2.2, and_self]

end Quic.Get24.X86_64
