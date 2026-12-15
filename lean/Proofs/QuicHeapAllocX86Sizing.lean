import Proofs.QuicHeapAllocX86Control

namespace Quic.HeapAlloc.X86_64
open X86 Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def addAt (s : Cpu) (dst : GPR) (a b pc : Val) : Cpu :=
  {move s dst (a + b) pc with flags := Flags.add .q a b s.flags}

theorem addImm (s : Cpu) (r : GPR) (v : Val) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm v), 4⟩ s =
      addAt s r (s.regs.get r) v (s.rip + 4) := by
  simp [addAt, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.trunc, Value.writeView, Size.mask, fullMask, Flags.addResult]

theorem addReg (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), 3⟩ s =
      addAt s dst (s.regs.get dst) (s.regs.get src) (s.rip + 3) := by
  simp [addAt, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.trunc, Value.writeView, Size.mask, fullMask, Flags.addResult]

theorem moveImmediate (s : Cpu) (r : GPR) (v : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg r) (.imm v), len⟩ s =
      move s r (v &&& 4294967295#64) (s.rip + BitVec.ofNat 64 len) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc, BitVec.and_self]

theorem conditionAE (a b : Val) (old : Flags) :
    Cc.eval .ae (Flags.sub .q a b old) = decide (b.toNat ≤ a.toNat) := by
  have carry : (Flags.sub .q a b old).cf = decide (a.toNat < b.toNat) := by
    simp [Flags.sub, Flags.subCF, Value.uval]
  change (!(Flags.sub .q a b old).cf) = _
  rw [carry]
  by_cases below : a.toNat < b.toNat
  · simp [below, show ¬ b.toNat ≤ a.toNat by omega]
  · simp [below, Nat.le_of_not_gt below]

def setupTrace (base : Val) : List Event :=
  [⟨addr base 23, 4, none⟩, ⟨addr base 27, 5, none⟩, ⟨addr base 32, 6, none⟩]

def sizingSetup (base : Val) (s : Cpu) : Cpu :=
  move (move (addAt s .rsi s.regs.rsi 16 (addr base 27)) .rcx 6 (addr base 32))
    .r10 64 (addr base 38)

theorem setup_steps {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 23) :
    Steps base (setupTrace base) s (sizingSetup base s) := by
  let x := addAt s .rsi s.regs.rsi 16 (addr base 27)
  let y := move x .rcx 6 (addr base 32)
  change Steps base [observe base 23 s, observe base 27 x, observe base 32 y] s _
  refine nextAt 23 ⟨.bin .add .q (.reg .rsi) (.imm 16), 4⟩
    (by decide) img live pc (by decide) (by decide +kernel) (u := x) ?_ ?_
  · rw [addImm _ _ _ live, pc]
    exact congrArg (addAt s .rsi s.regs.rsi 16) (addr_add base 23 4)
  refine nextAt 27 ⟨.mov .d (.reg .rcx) (.imm 6), 5⟩
    (by decide) img live rfl (by decide) (by decide +kernel) (u := y) ?_ ?_
  · rw [moveImmediate x _ _ _ live]
    exact congrArg (move x .rcx 6) (addr_add base 27 5)
  refine nextAt 32 ⟨.mov .d (.reg .r10) (.imm 64), 6⟩
    (by decide) img live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  rw [moveImmediate y _ _ _ live]
  exact congrArg (move y .r10 64) (addr_add base 32 6)

end Quic.HeapAlloc.X86_64
