import Expected.QuicIdleResetX86_64Deadline
import Proofs.QuicIdleResetX86_64Steps

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem addCarry (a b : Word) (f : Flags) :
    (Flags.add .q a b f).cf = decide ((a + b).toNat < b.toNat) := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega

def addInstr (a : AddStage) : Instr :=
  ⟨.bin .add .q (.reg .rax) (if a.memory then .mem {base := some .rsi} else .reg .r8), 3⟩

private theorem addStep (a : AddStage) (s : Cpu) (live : s.ms = none) :
    step (addInstr a) s =
      move (s.setFlags (Flags.add .q s.regs.rax (a.rhs s) s.flags)) .rax
        (s.regs.rax + a.rhs s) (s.rip + 3#64) := by
  cases a <;>
    simp [addInstr, AddStage.rhs, AddStage.memory, move, step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Value.writeView, Value.trunc, Regs.get, Flags.addResult, Size.mask, allOnes]

private def AddStage.disp : AddStage → Int
  | .double => 33
  | .triple => 28
  | .idleDeadline | .pingDeadline => 6

theorem add_equal : AddExpected := by
  intro a base s ip live image can
  let u := move (s.setFlags (Flags.add .q s.regs.rax (a.rhs s) s.flags)) .rax
    (s.regs.rax+a.rhs s) (address base (a.pc+3))
  let target := if checkedAdd s.regs.rax (a.rhs s) = none then a.failure else a.pc+5
  let t := u.setRip (address base target)
  have h1 : a.pc < 2^64 := by cases a <;> decide
  have h2 : a.pc+3 < 2^64 := by cases a <;> decide
  have dec1 : decode (byteImage.drop a.pc) = some (addInstr a) := by cases a <;> rfl
  have dec2 : decode (byteImage.drop (a.pc+3)) = some ⟨.jcc .b a.disp, 2⟩ := by cases a <;> rfl
  have direct : address base (a.pc+3) + 2#64 + (↑a.disp : Word) = address base a.failure := by
    cases a
    · exact (congrArg (· + 33#64) (sumAddr base 132 2)).trans (sumAddr base 134 33)
    · exact (congrArg (· + 28#64) (sumAddr base 137 2)).trans (sumAddr base 139 28)
    · exact (congrArg (· + 6#64) (sumAddr base 159 2)).trans (sumAddr base 161 6)
    · exact (congrArg (· + 6#64) (sumAddr base 237 2)).trans (sumAddr base 239 6)
  have e1 := fetched base a.pc s u (addInstr a)
    (address base a.pc, if a.memory then some (s.regs.rsi, 8) else none, none)
    image live ip dec1 h1
    (by cases a <;> simp [addInstr, AddStage.pc, AddStage.memory, observe,
      Quic.PTOPeriodUncapped.X86_64.observe, ip, Ea.addr, Ea.offset, Regs.get])
    (by rw [addStep _ _ live, ip, sumAddr])
  have flag : Cc.eval .b u.flags = decide (checkedAdd s.regs.rax (a.rhs s) = none) := by
    change (Flags.add .q s.regs.rax (a.rhs s) s.flags).cf = _
    rw [addCarry]
    unfold checkedAdd
    split <;> simp_all
  have e2 := fetched base (a.pc+3) u t ⟨.jcc .b a.disp, 2⟩ (plain base (a.pc+3))
    image live rfl dec2 h2 rfl (by
      by_cases overflow : checkedAdd s.regs.rax (a.rhs s) = none
      · have yes : Cc.eval .b u.flags = true := by simp only [flag, overflow, decide_true]
        have safe : canonical (u.rip + 2#64 + (↑a.disp : Word)) = true := by
          change canonical (address base (a.pc+3) + 2#64 + (↑a.disp : Word)) = true
          rwa [direct]
        refine (jumpTake u .b a.disp live yes safe).trans ?_
        change u.setRip (address base (a.pc+3)+2#64+(↑a.disp : Word)) = _
        rw [direct]
        simp only [t, target, overflow, if_true]
      · have no : Cc.eval .b u.flags = false := by simp only [flag, overflow, decide_false]
        refine (jumpSkip u .b a.disp live no).trans ?_
        change u.setRip (address base (a.pc+3)+BitVec.ofNat 64 2) = _
        rw [sumAddr, show a.pc+3+2 = a.pc+5 by omega]
        simp only [t, target, overflow, if_false])
  exact ⟨t, append e1 e2, rfl, rfl, rfl⟩

end Quic.IdleReset.X86_64
