import Proofs.QuicGet24X86_64
import Requirements.QuicGet24X86Trace

namespace Quic.Get24.X86_64

open X86

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
/-- Before the store, all three public pointers are unchanged. -/
theorem prefix_arguments_before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 8) :
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rsp = s.regs.rsp := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [executePrefix, instructions, combineFirst, shiftSecond,
      loadSecond, shiftFirst, loadFirst, loadThird, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
      Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext, Value.trunc,
      Value.writeView, Size.mask, Size.bytes, Flags.shiftCount, Flags.logic, Flags.fromResult]

theorem firstSeven_arguments (s : Cpu) (live : s.ms = none) :
    (firstSeven s).regs.rdi = s.regs.rdi ∧ (firstSeven s).regs.rsi = s.regs.rsi ∧
    (firstSeven s).regs.rsp = s.regs.rsp := by
  have h := firstSeven_protectedState s live
  simp only [protectedState, Prod.mk.injEq] at h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem prefix_late_arguments (s : Cpu) (live : s.ms = none) (n : Nat)
    (hn : n = 8 ∨ n = 9) :
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rsp = s.regs.rsp := by
  have seven := firstSeven_fields s live
  have args := firstSeven_arguments s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have clear := clearStatus_effect (callAfterStore s) store.2.2
  rcases hn with rfl | rfl
  · simp only [prefix_store, callAfterStore, store.2.1, args, and_self]
  · rw [prefix_clear, callBeforeReturn, clear.1]
    change (step storeOutput (firstSeven s)).regs.rdi = _ ∧
      (step storeOutput (firstSeven s)).regs.rsi = _ ∧
      (step storeOutput (firstSeven s)).regs.rsp = _
    rw [store.2.1]
    exact args

theorem prefix_arguments (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 10) :
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rsp = s.regs.rsp := by
  by_cases h : n < 8
  · exact prefix_arguments_before_store s live n h
  · exact prefix_late_arguments s live n (by omega)

theorem prefix_late_ip (s : Cpu) (live : s.ms = none) (n : Nat)
    (hn : n = 8 ∨ n = 9) :
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (instructionOffsets[n]!) := by
  have seven := firstSeven_fields s live
  have store := storeOutput_effect (firstSeven s) seven.1
  have ip8 : (callAfterStore s).rip = s.rip + 24#64 := by
    rw [callAfterStore, storeOutput_ip _ seven.1, firstSeven_ip s live]
    simp [BitVec.add_assoc]
  have ip9 : (callBeforeReturn s).rip = s.rip + 26#64 := by
    rw [callBeforeReturn, clearStatus_ip (callAfterStore s) store.2.2, ip8]
    simp [BitVec.add_assoc]
  rcases hn with rfl | rfl
  · simpa [prefix_store, instructionOffsets] using ip8
  · simpa [prefix_clear, instructionOffsets] using ip9

theorem prefix_ip (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 10) :
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (instructionOffsets[n]!) := by
  by_cases h : n < 8
  · exact (prefix_before_store s live n h).2.2
  · exact prefix_late_ip s live n (by omega)

set_option linter.unusedSimpArgs false in
theorem observe_prefix (s : Cpu) (base : Val) (live : s.ms = none) (ip : s.rip = base)
    (n : Nat) (hn : n < 10) :
    observe instructions[n]! (executePrefix n s) =
      (expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp)[n]! := by
  have args := prefix_arguments s live n hn
  have pos := prefix_ip s live n hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observe, instructions, instructionOffsets, expectedTrace, loadFirst, shiftFirst,
      loadSecond, shiftSecond, combineFirst, loadThird, storeOutput, clearStatus,
      returnInstruction, Ea.addr, Ea.offset, Regs.get, args, pos, ip, Size.bytes]

/-- The complete architectural trace depends only on the public addresses. -/
theorem modeledTrace_fixed (s : Cpu) (base : Val) (live : s.ms = none) (ip : s.rip = base) :
    modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp := by
  apply List.ext_getElem
  · simp [modeledTrace, expectedTrace]
  · intro i hi1 hi2
    have hi : i < 10 := by simpa [modeledTrace] using hi1
    simpa [modeledTrace, List.getElem?_eq_getElem hi2] using observe_prefix s base live ip i hi


/-- The trace exposes only the declared public addresses and has ten steps. -/
theorem scopedTraceExpected : ScopedTraceExpected := by
  intro s t base readable writable executable hs ht hp ho hsp
  constructor
  · rw [modeledTrace_fixed s base hs.running hs.ip,
      modeledTrace_fixed t base ht.running ht.ip, hp, ho, hsp]
  · simp [modeledTrace]

end Quic.Get24.X86_64
