import Models.QuicGet24X86_64
import Requirements.QuicGet24X86_64

namespace Quic.Get24.X86_64

open X86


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


theorem firstFive_protectedState (s : Cpu) (live : s.ms = none) :
    protectedState (step combineFirst (step shiftSecond (step loadSecond
      (step shiftFirst (step loadFirst s))))) = protectedState s := by
  simp [protectedState, combineFirst, shiftSecond, loadSecond, shiftFirst, loadFirst,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask,
    Flags.shiftCount, Flags.logic, Flags.fromResult]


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

set_option linter.unusedSimpArgs false in
private theorem combine_append (a b c : BitVec 8) :
    (((((a.zeroExtend 64 &&& 0xffffffff#64) <<< 16) &&& 0xffffffff#64 &&& 0xffffffff#64) |||
    (((b.zeroExtend 64 &&& 0xffffffff#64) <<< 8) &&& 0xffffffff#64 &&& 0xffffffff#64)) &&&
    0xffffffff#64 &&& 0xffffffff#64 ||| (c.zeroExtend 64 &&& 0xffffffff#64)) &&& 0xffffffff#64 =
    ((a ++ b) ++ c).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  intro hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = ((a ++ b) ++ c)[_]
  all_goals rw [BitVec.getElem_append] <;> simp [BitVec.getElem_append]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b c : BitVec 8) : ((a ++ b) ++ c).zeroExtend 64 =
    BitVec.ofNat 64 (65536 * a.toNat + 256 * b.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64), BitVec.toNat_ofNat]
  change ((a ++ b) ++ c).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- The computed value agrees with the pinned ETHLIB reference. -/
theorem firstSeven_reference (s : Cpu) (live : s.ms = none) :
    (firstSeven s).regs.rax = BitVec.ofNat 64 (Quic.Get24.reference
      (UInt8.ofBitVec (s.mem.read s.regs.rdi))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2)))) := by
  rw [firstSeven_rax s live, Quic.Get24.reference_eq]
  rw [combine_append, append_value]
  rfl

/-- Complete modeled sequence, with a canonical post-store return target. -/
theorem call_reference (s : Cpu) (live : s.ms = none)
    (target : canonical ((s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64
      (Quic.Get24.reference (UInt8.ofBitVec (s.mem.read s.regs.rdi))
        (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
        (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2)))))).readSize .q s.regs.rsp) = true) :
    let value := BitVec.ofNat 64 (Quic.Get24.reference
      (UInt8.ofBitVec (s.mem.read s.regs.rdi))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2))))
    (call s).mem = s.mem.writeSize .q s.regs.rsi value ∧
      (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
      (call s).rip = (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp ∧
      (call s).ms = none := by
  have h := call_effect s live (by rw [firstSeven_reference s live]; exact target)
  rw [firstSeven_reference s live] at h
  exact h





theorem image_decode :
    instructionOffsets.map (fun offset => decode (byteImage.drop offset)) =
      instructions.map some := by
  decide +kernel

/-- Writing `n` bytes leaves an address outside that span unchanged. -/
theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

/-- Under output/stack separation the call returns to the original return address. -/
theorem call_disjoint (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    let value := BitVec.ofNat 64 (Quic.Get24.reference
      (UInt8.ofBitVec (s.mem.read s.regs.rdi))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2))))
    (call s).mem = s.mem.writeSize .q s.regs.rsi value ∧
      (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
      (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none := by
  have h := output_preserves_return s.mem s.regs.rsi s.regs.rsp
    (BitVec.ofNat 64 (Quic.Get24.reference
      (UInt8.ofBitVec (s.mem.read s.regs.rdi))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2))))) disjoint
  have result := call_reference s live (by rw [h]; exact target)
  dsimp only at result
  rw [h] at result
  exact result


theorem firstSeven_nonvolatile (s : Cpu) (live : s.ms = none) :
    nonvolatile (firstSeven s) = nonvolatile s := by
  simp [nonvolatile, firstSeven, firstFive, combineFirst, shiftSecond, loadSecond,
    shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
    Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, byte_mask, Flags.shiftCount, Flags.logic,
    Flags.fromResult]

/-- The modeled call preserves the System V integer nonvolatile registers. -/
theorem call_nonvolatile (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    nonvolatile (call s) = nonvolatile s := by
  have seven := firstSeven_fields s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have clear := clearStatus_effect (callAfterStore s) store.2.2
  have mem : (callBeforeReturn s).mem = s.mem.writeSize .q s.regs.rsi
      (firstSeven s).regs.rax := clear.2.1.trans (firstEight_memory s live)
  have regs : (callBeforeReturn s).regs = {(firstSeven s).regs with rax := 0} := by
    rw [callBeforeReturn, clear.1]
    change {(step storeOutput (firstSeven s)).regs with rax := 0} = _
    rw [store.2.1]
  have preserve := output_preserves_return s.mem s.regs.rsi s.regs.rsp
    (firstSeven s).regs.rax disjoint
  have target' : canonical ((callBeforeReturn s).mem.readSize .q
      (callBeforeReturn s).regs.rsp) = true := by
    simpa [mem, regs, seven.2.2.2, preserve] using target
  have ret := return_effect (callBeforeReturn s) clear.2.2 target'
  simp [nonvolatile, call, ret.2.2.1, regs]
  simpa [nonvolatile, Prod.mk.injEq] using firstSeven_nonvolatile s live



theorem fetch_at (s : Cpu) (base : Val) (offset : Nat)
    (image : memoryImage base s.mem = byteImage)
    (ip : s.rip = base + BitVec.ofNat 64 offset)
    (offsetFits : offset < 2 ^ 64) :
    fetch base s = decode (byteImage.drop offset) := by
  unfold fetch
  rw [image, ip, BitVec.add_comm base (BitVec.ofNat 64 offset), BitVec.add_sub_cancel]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits]

/-- A disjoint output store leaves the instruction image unchanged. -/
theorem output_preserves_image (m : Mem) (base output value : Val)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = memoryImage base m := by
  simp only [memoryImage]
  apply List.map_congr_left
  intro i hi
  have bound : i < byteImage.length := List.mem_range.mp hi
  rw [writeOutput_frame m output _ value (fun j hj => disjoint i j bound hj)]


theorem prefix_firstSeven (s : Cpu) : executePrefix 7 s = firstSeven s := by
  simp only [executePrefix, instructions, List.take, List.foldl, firstSeven, firstFive]
theorem prefix_store (s : Cpu) : executePrefix 8 s = callAfterStore s := by
  simp only [executePrefix, instructions, List.take, List.foldl, callAfterStore, firstSeven, firstFive]
theorem prefix_clear (s : Cpu) : executePrefix 9 s = callBeforeReturn s := by
  simp only [executePrefix, instructions, List.take, List.foldl, callBeforeReturn,
    callAfterStore, firstSeven, firstFive]
theorem prefix_call (s : Cpu) : executePrefix 10 s = call s := by
  simp only [executePrefix, instructions, List.take, List.foldl, call, callBeforeReturn,
    callAfterStore, firstSeven, firstFive]

/-- The computation prefix advances through its seven instruction encodings. -/
theorem firstSeven_ip (s : Cpu) (live : s.ms = none) :
    (firstSeven s).rip = s.rip + 21#64 := by
  simp [firstSeven, firstFive, combineFirst, shiftSecond, loadSecond,
    shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
    Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, byte_mask, Flags.shiftCount, Flags.logic,
    Flags.fromResult, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem prefix_before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 8) :
    (executePrefix n s).mem = s.mem ∧ (executePrefix n s).ms = none ∧
      (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (instructionOffsets[n]!) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [executePrefix, instructions, instructionOffsets, combineFirst, shiftSecond,
      loadSecond, shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
      Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
      Value.writeView, Size.mask, Size.bytes, byte_mask, Flags.shiftCount, Flags.logic,
      Flags.fromResult, BitVec.add_assoc]

/-- The first eight fetches select the expected instruction from the loaded image. -/
theorem fetch_before_store (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base)
    (n : Nat) (hn : n < 8) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  have facts := prefix_before_store s live n hn
  have image' : memoryImage base (executePrefix n s).mem = byteImage := by
    rw [facts.1, image]
  have ip' : (executePrefix n s).rip = base + BitVec.ofNat 64 (instructionOffsets[n]!) := by
    rw [facts.2.2, ip]
  have offsetFits : instructionOffsets[n]! < 2 ^ 64 := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel
  rw [fetch_at _ base _ image' ip' offsetFits]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem storeOutput_ip (s : Cpu) (live : s.ms = none) :
    (step storeOutput s).rip = s.rip + 3#64 := by
  simp [storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem clearStatus_ip (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).rip = s.rip + 2#64 := by
  simp [clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]

/-- The final two fetches remain valid after the output write. -/
theorem fetch_after_store (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    fetch base (executePrefix 8 s) = some clearStatus ∧
      fetch base (executePrefix 9 s) = some returnInstruction := by
  have seven := firstSeven_fields s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have clear := clearStatus_effect (callAfterStore s) store.2.2
  have mem8 : (callAfterStore s).mem = s.mem.writeSize .q s.regs.rsi
      (firstSeven s).regs.rax := firstEight_memory s live
  have image8 : memoryImage base (callAfterStore s).mem = byteImage := by
    rw [mem8, output_preserves_image s.mem base s.regs.rsi _ disjoint, image]
  have image9 : memoryImage base (callBeforeReturn s).mem = byteImage := by
    rw [callBeforeReturn, clear.2.1, image8]
  have ip8 : (callAfterStore s).rip = base + 24#64 := by
    rw [callAfterStore, storeOutput_ip _ seven.1, firstSeven_ip s live, ip]
    simp [BitVec.add_assoc]
  have ip9 : (callBeforeReturn s).rip = base + 26#64 := by
    rw [callBeforeReturn, clearStatus_ip (callAfterStore s) store.2.2, ip8]
    simp [BitVec.add_assoc]
  constructor
  · rw [prefix_store, fetch_at _ base 24 image8 ip8 (by decide)]
    rfl
  · rw [prefix_clear, fetch_at _ base 26 image9 ip9 (by decide)]
    rfl

theorem fetch_prefix (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (n : Nat) (hn : n < 10) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  by_cases before : n < 8
  · exact fetch_before_store s base live image ip n before
  · have cases : n = 8 ∨ n = 9 := by omega
    rcases cases with rfl | rfl
    · simpa [instructions] using (fetch_after_store s base live image ip disjoint).1
    · simpa [instructions] using (fetch_after_store s base live image ip disjoint).2

theorem executePrefix_step (s : Cpu) (n : Nat) (hn : n < 10) :
    executePrefix (n + 1) s = step (instructions[n]!) (executePrefix n s) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [executePrefix, instructions, List.take, List.foldl, List.getElem!_cons_zero,
      List.getElem!_cons_succ]


theorem runFetched_prefix (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (n : Nat) (hn : n ≤ 10) :
    runFetched base s n = some (executePrefix n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 10 := by omega
    have previous := ih (by omega)
    have next := fetch_prefix s base live image ip disjoint n hn'
    simp [runFetched, previous, next, executePrefix_step s n hn']

/-- All ten instructions are fetched from the image before the modeled call returns. -/
theorem runFetched_call (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage) (ip : s.rip = base)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    runFetched base s 10 = some (call s) := by
  rw [runFetched_prefix s base live image ip disjoint 10 (by decide), prefix_call]

theorem firstSeven_ambient (s : Cpu) (live : s.ms = none) :
    ambient (firstSeven s) = ambient s := by
  have shift_df (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat)
      (cfU ofU afU : Bool) (f : Flags) : (Flags.shiftFlags k sz a res n cfU ofU afU f).df = f.df := by
    unfold Flags.shiftFlags Flags.fromResult
    rfl
  simp [ambient, firstSeven, firstFive, combineFirst, shiftSecond, loadSecond,
    shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
    Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, Flags.shiftCount, Flags.logic,
    Flags.fromResult, shift_df]

theorem storeOutput_ambient (s : Cpu) (live : s.ms = none) :
    ambient (step storeOutput s) = ambient s := by
  simp [ambient, storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem clearStatus_ambient (s : Cpu) (live : s.ms = none) :
    ambient (step clearStatus s) = ambient s := by
  simp [ambient, clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc,
    Value.writeView, Flags.logic, Flags.fromResult]

theorem return_ambient (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ambient (step returnInstruction s) = ambient s := by
  simp [ambient, returnInstruction, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg,
    Cpu.readMem, Regs.get, Regs.set, target, Value.writeView]

theorem call_ambient (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ambient (call s) = ambient s := by
  have seven := firstSeven_fields s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have clear := clearStatus_effect (callAfterStore s) store.2.2
  have mem : (callBeforeReturn s).mem = s.mem.writeSize .q s.regs.rsi
      (firstSeven s).regs.rax := clear.2.1.trans (firstEight_memory s live)
  have regs : (callBeforeReturn s).regs = {(firstSeven s).regs with rax := 0} := by
    rw [callBeforeReturn, clear.1]
    change {(step storeOutput (firstSeven s)).regs with rax := 0} = _
    rw [store.2.1]
  have preserve := output_preserves_return s.mem s.regs.rsi s.regs.rsp
    (firstSeven s).regs.rax disjoint
  have target' : canonical ((callBeforeReturn s).mem.readSize .q
      (callBeforeReturn s).regs.rsp) = true := by
    simpa [mem, regs, seven.2.2.2, preserve] using target
  rw [call, return_ambient (callBeforeReturn s) clear.2.2 target', callBeforeReturn,
    clearStatus_ambient (callAfterStore s) store.2.2, callAfterStore,
    storeOutput_ambient (firstSeven s) seven.1,
    firstSeven_ambient s live]

/-- This is a scoped theorem, not the section-8 baseline `equal` claim. -/
theorem scopedExpected : ScopedExpected := by
  intro s base readable writable executable entry
  have result := call_disjoint s entry.running entry.canonicalReturn entry.outputStack
  have fetches := runFetched_call s base entry.running entry.image entry.ip entry.outputCode
  have regs := call_nonvolatile s entry.running entry.canonicalReturn entry.outputStack
  have state := call_ambient s entry.running entry.canonicalReturn entry.outputStack
  dsimp only at result ⊢
  refine ⟨fetches, result.1, result.2.1, result.2.2.1, result.2.2.2.1,
    result.2.2.2.2, regs, state, ?_⟩
  intro address outside
  rw [result.1]
  exact writeOutput_frame s.mem s.regs.rsi address _ outside

end Quic.Get24.X86_64
