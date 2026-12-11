import Expected.QuicConnNewHistoryX86Fetch
import Proofs.QuicConnNewHistoryX86

namespace Quic.ConnNew.X86_64

open X86

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem writeN_frame (m : Mem) (base query value : Val) (n : Nat)
    (outside : ∀ i, i < n → query ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read query = m.read query := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have first : query ≠ base := by simpa using outside 0 (by omega)
    have rest : ∀ i, i < n → query ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have apart := outside (i + 1) (by omega)
      rw [BitVec.ofNat_add] at apart
      exact fun eq => apart (by rw [eq]; ac_rfl)
    simp only [Mem.writeN]
    rw [ih _ _ _ rest, Mem.read_write_ne _ _ _ _ first]

private theorem preserveImage (entry address : Val) (memory : Mem) (delta : Nat)
    (small : delta ≤ 16)
    (outside : ∀ i j, i < descriptorImage.length → j < 24 →
      entry + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j) :
    memoryImage entry (memory.writeSize .q (address + BitVec.ofNat 64 delta) 0) =
      memoryImage entry memory := by
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  apply congrArg UInt8.ofBitVec
  apply writeN_frame
  intro j bound
  have smallJ : j < 8 := bound
  have apart := outside i (delta + j) (List.mem_range.mp inside) (by omega)
  rw [BitVec.ofNat_add] at apart
  simpa [BitVec.add_assoc] using apart

private theorem fetchAt {entry : Val} {s : Cpu} {offset : Nat}
    (image : memoryImage entry s.mem = descriptorImage)
    (pc : s.rip = entry + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64) :
    fetch entry s = decodeDescriptor (descriptorImage.drop offset) := by
  unfold fetch
  rw [image, pc, BitVec.add_comm entry (BitVec.ofNat 64 offset), BitVec.add_sub_cancel]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

theorem descriptor_fetched : FetchedExpected := by
  intro entry s pc running image outside
  let address := descriptorAddress s
  generalize e1 : step descriptorInstructions[0] s = p1
  generalize e2 : step descriptorInstructions[1] p1 = p2
  generalize e3 : step descriptorInstructions[2] p2 = p3
  generalize e4 : step descriptorInstructions[3] p3 = p4
  generalize e5 : step descriptorInstructions[4] p4 = p5
  generalize e6 : step descriptorInstructions[5] p5 = p6
  have andOnes (v : Val) : v &&& 18446744073709551615#64 = v := by
    exact BitVec.and_allOnes
  have first : p1.ms = none ∧ p1.rip = entry + 4 ∧ p1.mem = s.mem ∧
      p1.regs.rax = (s.regs.rax <<< (7 : Nat)) ∧
      p1.regs.rbx = s.regs.rbx ∧ p1.regs.r15 = s.regs.r15 := by
    rw [← e1]
    simp [descriptorInstructions, step, Cpu.stopped, running, pc, Op.lockIllegal,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.writeOperand, Flags.shiftCount,
      Cpu.readOperand, Cpu.getReg, Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView,
      andOnes, BitVec.and_allOnes]
  obtain ⟨run1, pc1, mem1, rax1, rbx1, r15_1⟩ := first
  have second : p2.ms = none ∧ p2.rip = entry + 11 ∧ p2.mem = s.mem ∧
      p2.regs.rax = ((s.regs.rax <<< (7 : Nat)) + s.mem.readSize .q (s.regs.rbx + 0x890)) ∧
      p2.regs.r15 = s.regs.r15 := by
    rw [← e2]
    simp [descriptorInstructions, step, Cpu.stopped, run1, pc1, mem1, rax1, rbx1, r15_1,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
      Cpu.writeOperand, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, Flags.addResult,
      andOnes, BitVec.and_allOnes, BitVec.add_assoc]
  obtain ⟨run2, pc2, mem2, rax2, r15_2⟩ := second
  have third : p3.ms = none ∧ p3.rip = entry + 14 ∧ p3.mem = s.mem ∧ p3.regs.rax = address := by
    rw [← e3]
    simp [descriptorInstructions, descriptorAddress, address, step, Cpu.stopped, run2,
      pc2, mem2, rax2, r15_2, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Size.mask, Value.writeView, Flags.addResult, andOnes, BitVec.and_allOnes, BitVec.add_assoc]
    ac_rfl
  have fourth : p4.ms = none ∧ p4.rip = entry + 21 ∧ p4.mem = s.mem.writeSize .q address 0 := by
    rw [← e4]
    simp [descriptorInstructions, step, Cpu.stopped, third, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.writeMem,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, BitVec.add_assoc]
  have fifth : p5.ms = none ∧ p5.rip = entry + 29 ∧
      p5.mem = (s.mem.writeSize .q address 0).writeSize .q (address + 8) 0 := by
    have rax : p4.regs.rax = address := by
      rw [← e4]
      simp [descriptorInstructions, step, Cpu.stopped, third, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.writeMem]
    rw [← e5]
    simp [descriptorInstructions, step, Cpu.stopped, fourth, rax, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.writeMem,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, BitVec.add_assoc]
  have image4 : memoryImage entry p4.mem = descriptorImage := by
    rw [fourth.2.2]
    simpa using (preserveImage entry address s.mem 0 (by decide) outside).trans image
  have image5 : memoryImage entry p5.mem = descriptorImage := by
    rw [fifth.2.2]
    exact (preserveImage entry address (s.mem.writeSize .q address 0) 8 (by decide) outside).trans
      (by simpa using (preserveImage entry address s.mem 0 (by decide) outside).trans image)
  have fetch0 : fetch entry s = some descriptorInstructions[0] := by
    rw [fetchAt image (show s.rip = entry + BitVec.ofNat 64 0 by simpa using pc) (by decide)]
    decide +kernel
  have fetch1 : fetch entry p1 = some descriptorInstructions[1] := by
    rw [fetchAt (by rw [mem1]; exact image) (show p1.rip = entry + BitVec.ofNat 64 4 from pc1) (by decide)]
    decide +kernel
  have fetch2 : fetch entry p2 = some descriptorInstructions[2] := by
    rw [fetchAt (by rw [mem2]; exact image) (show p2.rip = entry + BitVec.ofNat 64 11 from pc2) (by decide)]
    decide +kernel
  have fetch3 : fetch entry p3 = some descriptorInstructions[3] := by
    rw [fetchAt (by rw [third.2.2.1]; exact image) (show p3.rip = entry + BitVec.ofNat 64 14 from third.2.1) (by decide)]
    decide +kernel
  have fetch4 : fetch entry p4 = some descriptorInstructions[4] := by
    rw [fetchAt image4 (show p4.rip = entry + BitVec.ofNat 64 21 from fourth.2.1) (by decide)]
    decide +kernel
  have fetch5 : fetch entry p5 = some descriptorInstructions[5] := by
    rw [fetchAt image5 (show p5.rip = entry + BitVec.ofNat 64 29 from fifth.2.1) (by decide)]
    decide +kernel
  refine ⟨p6, .next running fetch0 e1 (.next run1 fetch1 e2 (.next run2 fetch2 e3
    (.next third.1 fetch3 e4 (.next fourth.1 fetch4 e5 (.next fifth.1 fetch5 e6 (.done p6)))))), ?_⟩
  have result := descriptor_memory s running
  let last := descriptorInstructions.foldl (fun state instruction => step instruction state) s
  have same : last = p6 := by
    change step descriptorInstructions[5]
      (step descriptorInstructions[4] (step descriptorInstructions[3]
      (step descriptorInstructions[2] (step descriptorInstructions[1]
      (step descriptorInstructions[0] s))))) = p6
    rw [e1, e2, e3, e4, e5, e6]
  change last.mem = _ ∧ last.regs = _ ∧ last.rip = s.rip + 37 ∧ last.ms = none at result
  rw [same] at result
  rwa [pc] at result

end Quic.ConnNew.X86_64
