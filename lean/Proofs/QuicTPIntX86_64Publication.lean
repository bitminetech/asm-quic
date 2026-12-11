import Expected.QuicTPIntX86_64Publication
import Proofs.QuicTPIntX86_64Bridge
import Proofs.QuicTPIntX86_64Prefix

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem publication_setup_equal : PublicationSetupExpected := by
  intro base s pc live image apart
  let a := {s with mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx, rip := address base 289}
  let b := {a with regs := {a.regs with rdi := s.regs.r15+8}, rip := address base 293}
  let t := {b with regs := {b.regs with rcx := s.regs.rdx}, rip := address base 296}
  have mask (v : Val) : v &&& Size.mask .q = v := BitVec.and_allOnes
  have ex0 : step ⟨.mov .q (.mem {base := some .r15}) (.reg .rdx), 3⟩ s = a := by
    have k : s.rip+3#64 = address base 289 := pc ▸ advance base 286 3
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, mask, a, k]
  have ex1 : step ⟨.lea .q .rdi {base := some .r15, disp := 8}, 4⟩ a = b := by
    have k : a.rip+4#64 = address base 293 := advance base 289 4
    simp [step, Cpu.stopped, live, Ea.offset, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, a, b, k]
  have ex2 : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ b = t := by
    rw [moveRegQ b _ _ live]
    have k : b.rip+3#64 = address base 296 := advance base 293 3
    rw [k]
    rfl
  have mapped : memoryImage base a.mem = bytes := by
    rw [← image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact writeOutside _ _ _ _ 8 (apart i (List.mem_range.mp hi))
  exact fetched_next base s a t _ 286 _ live pc image (by decide) (by decide +kernel) ex0 <|
    fetched_next base a b t _ 289 _ live rfl mapped (by decide) (by decide +kernel) ex1 <|
    fetched_next base b t t _ 293 _ live rfl mapped (by decide) (by decide +kernel) ex2 (.done t)

theorem publication_finish_equal : PublicationFinishExpected := by
  intro base s pc live image
  let a := {s with regs := {s.regs with rax := s.regs.rdi}, rip := address base 301}
  let t := {(a.undefBit.2.setFlags (Flags.logic .d 0 a.undefBit.1 a.flags)) with
    regs := {a.regs with rax := 0}
    rip := address base 303}
  have ex0 : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = a := by
    rw [moveRegQ s _ _ live,pc,advance]
    rfl
  have ex1 : step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ a = t := by
    have k : a.rip+2#64 = address base 303 := advance base 301 2
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, k, a, t]
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
  exact fetched_next base s a t _ 298 _ live pc image (by decide) (by decide +kernel) ex0 <|
    fetched_next base a t t _ 301 _ live rfl image (by decide) (by decide +kernel) ex1 (.done t)

end Quic.TPInt.X86_64
