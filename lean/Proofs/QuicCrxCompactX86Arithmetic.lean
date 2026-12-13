import Proofs.QuicCrxCompactX86FirstGuard
import Proofs.QuicCrxCompactX86TailArith

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def added (s : State) (a : GPR) (b : Val) (n : Nat) : State :=
  let x := s.cpu.regs.get a
  withPC (withFlags (withRegs s (s.cpu.regs.set a (x+b))) (Flags.add .q x b s.cpu.flags))
    (offset s.cpu.rip n)

theorem stepAddQ (s : State) (a : GPR) (b : Source) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.bin .add .q (.reg a) b.operand, n⟩ s.cpu = (added s a (b.read s) n).cpu := by
  cases b <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Value.trunc, Size.mask, qMask, Flags.addResult, added, Source.operand,
    Source.read, withPC, withRegs, withFlags, offset]

def shifted62 (s : State) (a : GPR) : State :=
  let x := s.cpu.regs.get a
  let value := x >>> (62 : Nat)
  let (cf, cpu) := s.cpu.undefBit
  let (ofl, cpu) := cpu.undefBit
  let (af, cpu) := cpu.undefBit
  {s with cpu := {cpu with
    regs := cpu.regs.set a value
    flags := Flags.shiftFlags .shr .q x value 62 cf ofl af cpu.flags
    rip := offset cpu.rip 4}}

theorem stepShift62 (s : State) (a : GPR) (live : s.cpu.ms = none) :
    X86.step ⟨.shift .shr .q (.reg a) (.imm8 62), 4⟩ s.cpu = (shifted62 s a).cpu := by
  simp [shifted62, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, qMask, offset]

theorem shifted62NotZero (s : State) (a : GPR) :
    Cc.eval .ne (shifted62 s a).cpu.flags = decide (s.cpu.regs.get a >>> (62 : Nat) ≠ 0#64) := by
  unfold shifted62 Cc.eval
  dsimp only
  unfold Flags.shiftFlags
  simp [Flags.fromResult, Cpu.undefBit,
    Value.isZero, Value.trunc, Size.mask, qMask, BEq.beq]

end Quic.CrxCompact.X86_64
