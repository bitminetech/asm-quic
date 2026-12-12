import Proofs.QuicAllocSlotX86Fetch

namespace Quic.AllocSlot.X86_64

open X86 Registered

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false

theorem addr_add (base : Val) (a b : Nat) :
    addr base a + BitVec.ofNat 64 b = addr base (a+b) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

def move (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem loadQ (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg r) (.mem {base := some r}), 3⟩ s =
      move s r (s.mem.readSize .q (s.regs.get r)) (s.rip + 3) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem copyBase (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩ s =
      move s .r8 s.regs.rdi (s.rip + 3) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get, Value.trunc, Size.mask, allOnes, Value.writeView]

def preload (base : Val) (s : Cpu) : Cpu :=
  move (move (move s .rsi (s.mem.readSize .q s.regs.rsi) (addr base 3))
    .rdx (s.mem.readSize .q s.regs.rdx) (addr base 6)) .r8 s.regs.rdi (addr base 9)

theorem preload_steps (base : Val) (s : Cpu) (image : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = base) :
    Steps base [event (key base s) 0 (some (.read, s.regs.rsi, 8)),
      event (key base s) 3 (some (.read, s.regs.rdx, 8)),
      event (key base s) 6] s (preload base s) := by
  let s1 := move s .rsi (s.mem.readSize .q s.regs.rsi) (addr base 3)
  let s2 := move s1 .rdx (s.mem.readSize .q s.regs.rdx) (addr base 6)
  change Steps base (observe base 0 s :: observe base 3 s1 :: observe base 6 s2 :: []) s _
  refine nextAt 0 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩
    (by decide) image live (by simpa [addr] using pc) (by decide) (by decide +kernel) (u := s1) ?_ ?_
  · rw [loadQ _ _ live, pc]
    rfl
  refine nextAt 3 ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
    (by decide) image live rfl (by decide) (by decide +kernel) (u := s2) ?_ ?_
  · rw [loadQ s1 _ (show s1.ms = none from live)]
    exact congrArg (move s1 .rdx (s.mem.readSize .q s.regs.rdx)) (addr_add base 3 3)
  refine nextAt 6 ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩
    (by decide) image live rfl (by decide) (by decide +kernel) (u := preload base s) ?_ (.nil _)
  rw [copyBase s2 (show s2.ms = none from live)]
  exact congrArg (move s2 .r8 s.regs.rdi) (addr_add base 6 3)

end Quic.AllocSlot.X86_64
