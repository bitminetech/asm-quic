import Proofs.QuicAllocSlotX86Scan

namespace Quic.AllocSlot.X86_64

open X86 Registered
set_option linter.unusedSimpArgs false

def generation (s : Cpu) : Val := s.mem.readSize .d s.regs.r8

def loadGeneration (s : Cpu) : Cpu :=
  move s .rax (Value.trunc .d (generation s)) (s.rip+3)

theorem loadGeneration_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.mem {base := some .r8}), 3⟩ s = loadGeneration s := by
  simp [move, loadGeneration, generation, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.writeView, Value.trunc, Size.mask]

def nextGeneration (s : Cpu) : Val := Flags.addResult .d (Value.trunc .d s.regs.rax) 1

def incrementGeneration (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.inc .d (Value.trunc .d s.regs.rax) s.flags) (s.rip+2))
    .rax (nextGeneration s) (s.rip+2)

theorem incrementGeneration_step (s : Cpu) (live : s.ms = none) :
    step ⟨.un .inc .d (.reg .rax), 2⟩ s = incrementGeneration s := by
  simp [move, incrementGeneration, nextGeneration, flagsAt, step, Cpu.stopped, live,
    Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, Flags.addResult,
    BitVec.and_assoc]

def storeGeneration (s : Cpu) : Cpu :=
  writeAt s (s.mem.writeSize .d s.regs.r8 (Value.trunc .d s.regs.rax)) (s.rip+3)

theorem storeGeneration_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .r8}) (.reg .rax), 3⟩ s = storeGeneration s := by
  simp [writeAt, storeGeneration, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

def storeInUse (s : Cpu) : Cpu :=
  writeAt s (s.mem.writeSize .d (s.regs.r8+4) 1) (s.rip+8)

theorem storeInUse_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.imm 1), 8⟩ s = storeInUse s := by
  simp [writeAt, storeInUse, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Value.trunc, Size.mask]

def afterHeader (base : Val) (s : Cpu) : Cpu :=
  storeInUse (storeGeneration (incrementGeneration (loadGeneration {s with rip := addr base 29})))

set_option maxHeartbeats 2000000 in
theorem header_steps (p : Public) (s : Cpu) (im : HasImage p.entry s.mem)
    (live : s.ms = none) (pc : s.rip = addr p.entry 19) (available : s.flags.zf = true)
    (canon : canonical (addr p.entry 29) = true)
    (apart : CodeApart p.entry s.regs.r8 4) :
    Steps p.entry [event p 19, event p 29 (some (.read, s.regs.r8, 4)), event p 32,
      event p 34 (some (.write, s.regs.r8, 4)), event p 37 (some (.write, s.regs.r8+4, 4))]
      s (afterHeader p.entry s) := by
  let q := {s with rip := addr p.entry 29}
  let r := loadGeneration q
  let u := incrementGeneration r
  let t := storeGeneration u
  have rpc : r.rip = addr p.entry 32 := addr_add _ 29 3
  have upc : u.rip = addr p.entry 34 := by
    change r.rip + 2#64 = _
    rw [rpc]
    exact addr_add _ 32 2
  have tpc : t.rip = addr p.entry 37 := by
    change u.rip + 3#64 = _
    rw [upc]
    exact addr_add _ 34 3
  refine nextAt 19 ⟨.jcc .e 8, 2⟩ (by decide) im live pc (by decide) (by decide +kernel) (u := q) ?_ ?_
  · apply branchTaken s live .e 8 _ available _ canon
    rw [pc, show addr p.entry 19 + 2#64 = addr p.entry 21 from addr_add _ 19 2]
    exact addr_add _ 21 8
  refine nextAt (s := q) 29 ⟨.mov .d (.reg .rax) (.mem {base := some .r8}), 3⟩ (by decide) im live rfl
    (by decide) (by decide +kernel) (u := r) (loadGeneration_step q live) ?_
  refine nextAt (s := r) 32 ⟨.un .inc .d (.reg .rax), 2⟩ (by decide) im live rpc
    (by decide) (by decide +kernel) (u := u) (incrementGeneration_step r live) ?_
  refine nextAt (s := u) 34 ⟨.mov .d (.mem {base := some .r8}) (.reg .rax), 3⟩ (by decide) im live upc
    (by decide) (by decide +kernel) (u := t) (storeGeneration_step u live) ?_
  have im' : HasImage p.entry t.mem := image_write _ _ _ _ .d im apart
  exact nextAt (s := t) 37 ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.imm 1), 8⟩
    (by decide) im' live tpc (by decide) (by decide +kernel) (storeInUse_step t live) (.nil _)

end Quic.AllocSlot.X86_64
