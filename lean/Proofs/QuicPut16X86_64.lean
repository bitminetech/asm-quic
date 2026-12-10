import Models.QuicPut16X86_64

namespace Quic.Put16.X86_64
open X86

/-- The recorded offsets are covered by the scoped decoder. -/
theorem decode_bytes : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

/-- The first instruction reads four input bytes into ECX. -/
theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩ s
    after.regs = { s.regs with rcx := (s.mem.readSize .d s.regs.rdi) &&& 0xffffffff#64 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Value.trunc, Size.mask]

/-- Rotating the low word uses the pinned x86 rotate operation. -/
theorem rotate_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩ s
    after.regs = { s.regs with rcx := (Value.writeView .w s.regs.rcx
      (Flags.rotResult .rol .w (Value.trunc .w s.regs.rcx) s.flags.cf 8)) } ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Flags.rotMasked, Flags.rotReduced,
    Size.bits, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- A word rotation by eight swaps its two low bytes. -/
theorem rotate_swaps_bytes (v : Val) (cf : Bool) :
    (Flags.rotResult .rol .w v cf 8).truncate 16 =
      (v.truncate 8 ++ (v >>> 8).truncate 8) := by
  have mask (j : Nat) : (65535#64).getLsbD j = decide (j < 16) := by
    change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 16 <;> simp [h, show j < 16 → j < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_append]
  simp only [Flags.rotResult, Value.trunc, Size.bits, Size.mask, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  intro bound
  by_cases h : i < 8
  · simp [mask, h, bound, show 8 + i < 16 by omega]
  · have lo : 8 ≤ i := by omega
    simp [mask, h, bound, show i < 64 by omega, show ¬8 + i < 16 by omega,
      show i - 8 < 16 by omega, show i - 8 < 8 by omega]

/-- The word store writes only the two output bytes. -/
theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .w (.mem {base := some .rsi}) (.reg .rcx), 3⟩ s
    after.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w s.regs.rcx) ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, Ea.addr, Ea.offset]

/-- Clearing EAX returns success without a memory access. -/
theorem status_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]

/-- Return reads the caller's stack continuation and restores the stack pointer. -/
theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]


set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The four-instruction body composes the load, rotate, store and status. -/
theorem body_effect (s : Cpu) (running : s.ms = none) :
    let value := s.mem.readSize .d s.regs.rdi &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) s.flags.cf 8)
    let final := executeBody s
    final.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w rotated) ∧
    final.regs = {s.regs with rcx := rotated, rax := 0} ∧ final.ms = none := by
  let s1 := step instructions[0]! s
  let s2 := step instructions[1]! s1
  let s3 := step instructions[2]! s2
  have h1 := load_effect s running
  have h2 := rotate_effect s1 (by simpa [s1, instructions] using h1.2.2.2)
  have h3 := store_effect s2 (by simpa [s2, instructions] using h2.2.2.2)
  have h4 := status_effect s3 (by simpa [s3, instructions] using h3.2.2.2)
  simp_all [executeBody, instructions, s1, s2, s3, Flags.rotResult]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The modeled body and return compose when the resulting return target is canonical. -/
theorem whole_call (s : Cpu) (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    let value := s.mem.readSize .d s.regs.rdi &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) s.flags.cf 8)
    let final := execute s
    final.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w rotated) ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
    final.rip = final.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  have body := body_effect s running
  have ret := return_effect (executeBody s) body.2.2 (by simpa [body.2.1] using target)
  have exec : execute s = step ⟨.ret, 1⟩ (executeBody s) := by rfl
  rw [exec]
  simp_all

end Quic.Put16.X86_64
