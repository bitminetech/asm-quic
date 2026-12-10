import Requirements.QuicRingFreeX86_64Equal
import Std.Tactic.BVDecide

namespace Quic.RingFree.X86_64

open X86

set_option linter.unusedSimpArgs false

theorem decode_image : offsets.map (fun offset => decode (byteImage.drop offset)) =
    instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [byteImage.length] := by
  decide +kernel

theorem loadCount_rax (s : Cpu) (live : s.ms = none) :
    (step loadCount s).regs.rax = s.mem.readSize .q (s.regs.rdi + 0x8a8) := by
  simp [loadCount, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes]

theorem compareCapacity_carry (s : Cpu) (live : s.ms = none) :
    (step compareCapacity s).flags.cf =
      s.regs.rax.ult (s.mem.readSize .q (s.regs.rdi + 0x898)) := by
  simp [compareCapacity, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.sub,
    Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, BitVec.ult]
  have masked (x : BitVec 64) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [masked]

theorem selectBelow_rax (s : Cpu) (live : s.ms = none) :
    (step selectBelow s).regs.rax =
      Value.writeView .b s.regs.rax (if s.flags.cf then 1 else 0) := by
  cases h : s.flags.cf <;>
    simp [selectBelow, step, Cpu.stopped, live, Op.lockIllegal, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Cc.eval, h]

set_option maxHeartbeats 3000000 in
theorem prefixFour_reference (s : Cpu) (live : s.ms = none) :
    (executePrefix 4 s).regs.rax = referenceValue s := by
  simp [executePrefix, instructions, zeroExtend, selectBelow, compareCapacity, loadCount,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.uval, Value.trunc, Value.writeView, Value.zext,
    Size.mask, Cc.eval, referenceValue, Quic.RingFree.available, UInt64.toNat]
  have masked (x : BitVec 64) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp only [masked]
  generalize s.mem.readSize .q (s.regs.rdi + 2216#64) = x
  generalize s.mem.readSize .q (s.regs.rdi + 2200#64) = y
  split <;> simp_all <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
  all_goals
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 3000000 in
theorem prefix_before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 5) :
    (executePrefix n s).ms = none ∧ (executePrefix n s).mem = s.mem ∧
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rsp = s.regs.rsp ∧
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [executePrefix, instructions, offsets, zeroExtend, selectBelow, compareCapacity, loadCount,
      step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Value.zext, Size.mask, Cc.eval, BitVec.add_assoc]

theorem storeOutput_effect (s : Cpu) (live : s.ms = none) :
    (step storeOutput s).mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
      (step storeOutput s).regs = s.regs ∧ (step storeOutput s).ms = none := by
  simp [storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [full]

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

theorem prefix_five (s : Cpu) : executePrefix 5 s = step storeOutput (executePrefix 4 s) := rfl
theorem prefix_six (s : Cpu) : executePrefix 6 s = step clearStatus (executePrefix 5 s) := rfl
theorem prefix_seven (s : Cpu) : executePrefix 7 s = step returnInstruction (executePrefix 6 s) := rfl

theorem call_effect (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    (call s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) ∧
    (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
    (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none := by
  have four := prefix_before_store s e.running 4 (by decide)
  have value := prefixFour_reference s e.running
  have store := storeOutput_effect (executePrefix 4 s) four.1
  have fiveMem : (executePrefix 5 s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) := by
    rw [prefix_five, store.1, four.2.1, four.2.2.2.1, value]
  have fiveRegs : (executePrefix 5 s).regs = (executePrefix 4 s).regs := by
    rw [prefix_five, store.2.1]
  have fiveLive : (executePrefix 5 s).ms = none := by rw [prefix_five, store.2.2]
  have clear := clearStatus_effect (executePrefix 5 s) fiveLive
  have sixMem : (executePrefix 6 s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) := by
    rw [prefix_six, clear.2.1, fiveMem]
  have sixRegs : (executePrefix 6 s).regs = {(executePrefix 4 s).regs with rax := 0} := by
    rw [prefix_six, clear.1, fiveRegs]
  have sixLive : (executePrefix 6 s).ms = none := by rw [prefix_six, clear.2.2]
  have stack := output_preserves_return s.mem s.regs.rsi s.regs.rsp (referenceValue s) e.outputStack
  have target : canonical ((executePrefix 6 s).mem.readSize .q (executePrefix 6 s).regs.rsp) = true := by
    rw [sixMem, sixRegs]
    simpa [four.2.2.2.2.1, stack] using e.canonicalReturn
  have ret := return_effect (executePrefix 6 s) sixLive target
  simp only [call, prefix_seven, ret.1, ret.2.1, ret.2.2.1, ret.2.2.2,
    sixMem, sixRegs, four.2.2.2.2.1, stack, and_self]


end Quic.RingFree.X86_64
