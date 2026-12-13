import Proofs.QuicCrxCompactX86Memory

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def withPC (s : State) (pc : Word) : State := {s with cpu := {s.cpu with rip := pc}}

def withRegs (s : State) (regs : Regs) : State := {s with cpu := {s.cpu with regs := regs}}

def withFlags (s : State) (flags : Flags) : State := {s with cpu := {s.cpu with flags := flags}}

theorem cmpBelow (a b : Word) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]

theorem cmpAboveEq (a b : Word) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  have h := cmpBelow a b f
  change (Flags.sub .q a b f).cf = _ at h
  by_cases le : b.toNat ≤ a.toNat <;> simp [Cc.eval, h, le, show (a.toNat < b.toNat) ↔ ¬ b.toNat ≤ a.toNat by omega]

theorem cmpEqual (a b : Word) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
    Value.trunc, Size.mask, qMask]
  have eq : a - b = 0 ↔ a = b := by bv_omega
  simpa [BEq.beq] using eq

theorem cmpAbove (a b : Word) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have hc := cmpBelow a b f
  have hz := cmpEqual a b f
  change (Flags.sub .q a b f).cf = _ at hc
  change (Flags.sub .q a b f).zf = _ at hz
  simp only [Cc.eval, hc, hz]
  by_cases h : b.toNat < a.toNat
  · have ne : a ≠ b := by bv_omega
    simp [h, ne, show ¬ a.toNat < b.toNat by omega]
  · by_cases eq : a = b
    · simp [eq, h]
    · have lt : a.toNat < b.toNat := by bv_omega
      simp [h, lt]

theorem stepCmpQ (a b : GPR) (s : State) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg a) (.reg b), n⟩ s.cpu =
      (withPC (withFlags s (Flags.sub .q (s.cpu.regs.get a) (s.cpu.regs.get b) s.cpu.flags))
        (offset s.cpu.rip n)).cpu := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, qMask,
    withPC, withFlags, offset]

theorem stepCmpImmQ (a : GPR) (b : Word) (s : State) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg a) (.imm b), n⟩ s.cpu =
      (withPC (withFlags s (Flags.sub .q (s.cpu.regs.get a) b s.cpu.flags))
        (offset s.cpu.rip n)).cpu := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, qMask,
    withPC, withFlags, offset]

theorem stepBranch (c : Cc) (d : Val) (s : State) (n : Nat) (live : s.cpu.ms = none)
    (safe : Cc.eval c s.cpu.flags = true → canonical (offset s.cpu.rip n + d) = true) :
    X86.step ⟨.jcc c d, n⟩ s.cpu = (withPC s
      (if Cc.eval c s.cpu.flags then offset s.cpu.rip n + d else offset s.cpu.rip n)).cpu := by
  by_cases h : Cc.eval c s.cpu.flags = true
  · have ok : canonical (s.cpu.rip + BitVec.ofNat 64 n + (d : Val)) = true := safe h
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, h, Cpu.setRip, Cpu.setRipChecked, withPC,
      offset, ok]
  · simp [X86.step, Cpu.stopped, live, Op.lockIllegal, h, Cpu.setRip, withPC, offset]

theorem stepLoadQ (a : GPR) (ea : Ea) (unlocked : ea.lock = false) (s : State) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.mov .q (.reg a) (.mem ea), n⟩ s.cpu = (withPC
      (withRegs s (s.cpu.regs.set a (s.cpu.mem.readSize .q (ea.addr s.cpu (offset s.cpu.rip n)))))
      (offset s.cpu.rip n)).cpu := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView, unlocked,
    Value.trunc, Size.mask, qMask, withPC, withRegs, offset]

theorem stepMovQ (a b : GPR) (s : State) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.mov .q (.reg a) (.reg b), n⟩ s.cpu = (withPC
      (withRegs s (s.cpu.regs.set a (s.cpu.regs.get b))) (offset s.cpu.rip n)).cpu := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask, qMask, withPC, withRegs, offset]

end Quic.CrxCompact.X86_64
