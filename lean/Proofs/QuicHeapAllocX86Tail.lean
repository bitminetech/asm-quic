import Proofs.QuicHeapAllocX86Control

namespace Quic.HeapAlloc.X86_64
open X86 Registered

set_option linter.unusedSimpArgs false

def zeroAt (s : Cpu) (r : GPR) (pc : Val) : Cpu :=
  let (af, q) := s.undefBit
  {move q r 0 pc with flags := Flags.logic .d 0 af q.flags}

theorem effectZero (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), 2⟩ s = zeroAt s r (s.rip + 2) := by
  simp [zeroAt, move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Value.trunc, Value.writeView, Size.mask, Cpu.undefBit]

def payloadStore (s : Cpu) (pc : Val) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rsi, rip := pc}

theorem effectStore (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rsi), 3⟩ s =
      payloadStore s (s.rip + 3) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [payloadStore, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, mask]

def returnState (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}

theorem effectReturn (s : Cpu) (live : s.ms = none)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = returnState s := by
  simp [returnState, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, dest, Value.writeView]

theorem emptyToStore {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 218) :
    Steps base [⟨addr base 218, 2, none⟩] s (zeroAt s .rsi (addr base 220)) := by
  change Steps base [observe base 218 s] s _
  refine nextAt 218 ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
    (by decide) img live pc (by decide) (by decide +kernel) ?_ (.nil _)
  rw [effectZero _ _ live, pc]
  exact congrArg (zeroAt s .rsi) (addr_add base 218 2)

set_option maxRecDepth 5000 in

theorem storeToReturn {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 220)
    (apart : CodeApart base s.regs.rdx 8)
    (target : canonical ((s.mem.writeSize .q s.regs.rdx s.regs.rsi).readSize .q s.regs.rsp) = true) :
    let out := payloadStore s (addr base 223)
    let status := zeroAt out .rax (addr base 225)
    Steps base [⟨addr base 220, 3, some (.write, s.regs.rdx, 8)⟩,
      ⟨addr base 223, 2, none⟩, ⟨addr base 225, 1, some (.read, s.regs.rsp, 8)⟩]
      s (returnState status) := by
  dsimp only
  let out := payloadStore s (addr base 223)
  let status := zeroAt out .rax (addr base 225)
  have imageOut : HasImage base out.mem := image_write _ _ _ _ _ img apart
  change Steps base [observe base 220 s, observe base 223 out, observe base 225 status] s _
  refine nextAt 220 ⟨.mov .q (.mem {base := some .rdx}) (.reg .rsi), 3⟩
    (by decide) img live pc (by decide) (by decide +kernel) (u := out) ?_ ?_
  · rw [effectStore _ live, pc]
    exact congrArg (payloadStore s) (addr_add base 220 3)
  refine nextAt 223 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) imageOut live rfl (by decide) (by decide +kernel) (u := status) ?_ ?_
  · rw [effectZero out .rax live]
    exact congrArg (zeroAt out .rax) (addr_add base 223 2)
  exact nextAt 225 ⟨.ret, 1⟩ (by decide) imageOut live rfl (by decide)
    (by decide +kernel) (effectReturn status live target) (.nil _)

end Quic.HeapAlloc.X86_64
