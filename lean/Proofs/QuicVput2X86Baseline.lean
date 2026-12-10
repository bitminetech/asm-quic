import Expected.QuicVput2X86Baseline
import Proofs.QuicVput2Contract
import Proofs.QuicVput2X86_64Equal

namespace Quic.Vput2.X86_64

open X86 Quic.Put24.Contract Contract

private theorem projection (os : OS) : All os (@Projected os) := by
  intro load s entry
  change modeledPCs load.actualEntry s.cpu = _ ∧ modeledDataAddresses load.actualEntry s.cpu = _
  have pcs := modeled_pcs_from_entry _ _ entry.machine.1 entry.machine.2.1
  have data := modeled_data_addresses_from_entry _ _ entry.machine.1 entry.machine.2.1
  cases os <;> exact ⟨pcs, data⟩

set_option linter.unusedSimpArgs false in
private theorem priorIndependent : PriorIndependent := by
  intro b₁ b₂ s₁ s₂ e₁ e₂ same i hi
  rw [execution b₁ s₁ e₁, execution b₂ s₂ e₂,
    (whole_call s₁ e₁.2.1 (entry_target _ _ e₁)).1,
    (whole_call s₂ e₂.2.1 (entry_target _ _ e₂)).1, same]
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  all_goals
    have apart (p : Val) : p ≠ p + 1 := by bv_omega
    simp [Mem.read_write_same, Mem.read_write_ne, apart]

private theorem final_ambient (base : Val) (s : Cpu) (entry : ScopedEntry base s) :
    ambient (final base s) = ambient s := by
  have live := entry.2.1
  have body := body_effect s live
  have target : canonical ((executeBody s).mem.readSize .q (executeBody s).regs.rsp) = true := by
    rw [body.2.2.1]
    exact entry_target base s entry
  have shift_df (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat)
      (cfU ofU afU : Bool) (f : Flags) : (Flags.shiftFlags k sz a res n cfU ofU afU f).df = f.df := by
    unfold Flags.shiftFlags Flags.fromResult
    rfl
  rw [execution base s entry]
  have ret : ambient (execute s) = ambient (executeBody s) := by
    simp [ambient, execute, step, Cpu.stopped, Op.lockIllegal, body.2.2.2.1,
      Cpu.setReg, Cpu.readMem, Regs.get, Regs.set, target, Value.writeView]
  rw [ret]
  simp [ambient, executeBody, instructions, output, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, Flags.logic,
    Flags.fromResult, Flags.logic, shift_df]

private theorem status (base : Val) (s : Cpu) (entry : ScopedEntry base s) :
    (final base s).regs.rax = 0 := by
  rw [(call_guarantee _ _ entry).1]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  unfold requirementsFor
  apply equal_of_evidence
  · exact direct_target_after_slide _
  · exact equal.referenceStatus
  · intro load s entry
    rw [status _ _ entry.machine]
    exact (by decide : (0 : Val) ≠ 1)
  · exact equal.referenceOutput
  · exact priorIndependent
  · intro load s entry failure
    exact (failure (by rw [status _ _ entry.machine])).elim
  · exact ⟨equal.referenceOutput, equal.referenceStatus⟩
  · refine ⟨equal.memoryBounds, ?_⟩
    intro load s entry
    apply Quic.Vput2.Contract.footprint_from_extents
    · cases os <;> exact entry.machine.2.2.2.2.2.1
    · exact entry.machine.2.2.1
    · exact entry.machine.2.2.2.1
    · intro _
      cases os <;> exact entry.machine.2.2.2.2.1
  · refine ⟨equal.callingConvention, ?_⟩
    intro load s entry
    exact ⟨(equal.callingConvention _ _ entry.machine).2.1.trans entry.link, final_ambient _ _ entry.machine⟩
  · exact equal.terminationAndBounds
  · exact ⟨projection os, equal.publicControlAndAddresses⟩
  · exact ⟨equal.referenceOutput, equal.memoryBounds⟩
  · intro load s entry
    exact ⟨projection os load s entry, fun _ _ _ same => congrArg _ same⟩
  · exact (by decide +kernel : instructions.all ordinary = true)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vput2.X86_64
