import Expected.QuicGet24X86Baseline
import Proofs.QuicGet24Contract
import Proofs.QuicGet24X86Equal

namespace Quic.Get24.X86_64

open X86 Contract

private theorem trace (os : OS) : All os (Trace os) := by
  intro load s entry
  rw [Trace, (accessAndFrame _ _ _ _ _ entry.machine).1]
  cases os <;> simp [expectedTrace, fetches, OS.profile, publicKey, dataAccesses, Profile.stack]

private theorem first_seven_registers (s : Cpu) (live : s.ms = none) :
    stableRegs (firstSeven s) = stableRegs s := by
  simp [stableRegs, firstSeven, firstFive, combineFirst, shiftSecond, loadSecond,
    shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
    Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, Flags.shiftCount, Flags.logic, Flags.fromResult]

private theorem complete_register_frame : RegisterFrame := by
  intro s base r w x entry
  have seven := firstSeven_fields s entry.entry.running
  have store := storeOutput_effect (firstSeven s) seven.1
  have clear := clearStatus_effect (callAfterStore s) store.2.2
  have mem : (callBeforeReturn s).mem = s.mem.writeSize .q s.regs.rsi
      (firstSeven s).regs.rax := clear.2.1.trans (firstEight_memory s entry.entry.running)
  have regs : (callBeforeReturn s).regs = {(firstSeven s).regs with rax := 0} := by
    rw [callBeforeReturn, clear.1]
    change {(step storeOutput (firstSeven s)).regs with rax := 0} = _
    rw [store.2.1]
  have preserve := output_preserves_return s.mem s.regs.rsi s.regs.rsp
    (firstSeven s).regs.rax entry.entry.outputStack
  have target : canonical ((callBeforeReturn s).mem.readSize .q
      (callBeforeReturn s).regs.rsp) = true := by
    simpa [mem, regs, seven.2.2.2, preserve] using entry.entry.canonicalReturn
  have ret := return_effect (callBeforeReturn s) clear.2.2 target
  simpa only [stableRegs, call, ret.2.2.1, regs] using first_seven_registers s entry.entry.running

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  unfold requirementsFor
  apply equal_of_evidence
  · intro load s entry
    exact statusGuarantee _ _ _ _ _ entry.machine
  · intro load s entry
    rw [(statusGuarantee _ _ _ _ _ entry.machine).1]
    decide
  · exact referenceGuarantee
  · exact priorIndependent
  · intro load s entry
    dsimp only
    intro failure
    exact (failure (statusGuarantee _ _ _ _ _ entry.machine).1).elim
  · intro load s entry
    exact ⟨(exactEffect _ _ _ _ _ entry.machine).1, statusGuarantee _ _ _ _ _ entry.machine⟩
  · intro load s entry
    have bounded : Footprint os.profile (publicKey os load s) :=
      footprint_from_extents _ _ (by cases os <;> exact entry.machine.codeExtent)
        entry.machine.inputExtent entry.machine.outputExtent (fun _ => entry.machine.stackExtent)
    exact ⟨bounded, trace os load s entry, (accessAndFrame _ _ _ _ _ entry.machine).2⟩
  · exact ⟨callGuarantee, complete_register_frame⟩
  · intro load s entry
    cases os <;> exact tenFetchedSteps _ _ _ _ _ entry.machine
  · exact trace os
  · exact ⟨referenceGuarantee, exactEffect⟩
  · intro load s entry
    exact ⟨trace os load s entry, fun _ _ _ same => congrArg _ same⟩
  · exact (by decide +kernel : instructions.all ordinary = true)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Get24.X86_64
