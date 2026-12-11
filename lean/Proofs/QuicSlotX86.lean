import Expected.QuicSlotX86
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64

open X86 Quic.Put24.Contract

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

theorem code_decodes : DecodeSitesExpected := by
  intro p h
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem indexMaskNat (v : Word) : v.toNat &&& 4294967295 = index v := by
  change v.toNat &&& (2^32 - 1) = index v
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 32

theorem first_branch : FirstBranchExpected := by
  intro s running target
  change canonical (s.rip + 37#64) = true at target
  dsimp only
  simp only [executePrefix, List.foldl_cons, List.foldl_nil]
  have d0 : instructionAt 0 = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ := rfl
  have d3 : instructionAt 3 = some ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ := rfl
  have d5 : instructionAt 5 = some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
  have d8 : instructionAt 8 = some ⟨.jcc .ae 27, 2⟩ := rfl
  let h := s.mem.readSize .q s.regs.rcx
  let b := s.mem.readSize .q s.regs.rsi
  let s1 : Cpu := {s with regs := {s.regs with rcx := h}, rip := s.rip + 3}
  let s2 : Cpu := {s1 with regs := {s1.regs with rax := h &&& 4294967295#64}, rip := s1.rip + 2}
  let s3 : Cpu := {s2 with flags := Flags.sub .q s2.regs.rax b s2.flags, rip := s2.rip + 3}
  have afterLoad : prefixStep s 0 = s1 := by
    simp [prefixStep, d0, step, running, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, s1, h,
      Quic.Rd8.X86_64.allOnes]
  have afterLow : prefixStep s1 3 = s2 := by
    simp [prefixStep, d3, step, running, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, s1, s2, BitVec.and_assoc]
  have afterCompare : prefixStep s2 5 = s3 := by
    simp [prefixStep, d5, step, running, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Regs.get,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, s3, s2, s1, b, Quic.Rd8.X86_64.allOnes]
  rw [afterLoad, afterLow, afterCompare]
  simp [prefixStep, d8, step, running, Cpu.stopped, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult, Value.uval, Quic.Rd8.X86_64.allOnes,
    s3, s2, s1, h, b, BitVec.add_assoc, target, indexMaskNat]
  split <;> simp_all

end Quic.Slot.X86_64
