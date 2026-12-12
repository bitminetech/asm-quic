import Proofs.QuicAllocSlotX86Clear

namespace Quic.AllocSlot.X86_64

open X86 Registered
set_option linter.unusedSimpArgs false

def computeOffset (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.sub .q s.regs.r8 s.regs.rdi s.flags) (s.rip+3))
    .r8 (s.regs.r8-s.regs.rdi) (s.rip+3)

theorem computeOffset_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩ s = computeOffset s := by
  simp [computeOffset, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, allOnes64, Flags.subResult]

def storeOffset (s : Cpu) : Cpu :=
  writeAt s (s.mem.writeSize .q s.regs.rcx s.regs.r8) (s.rip+3)

theorem storeOffset_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8), 3⟩ s = storeOffset s := by
  simp [storeOffset, writeAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes64]

def successStatus (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

theorem successStatus_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = successStatus s := by
  simp [successStatus, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

def succeeded (s : Cpu) : Cpu :=
  let q := successStatus (storeOffset (computeOffset s))
  {q with regs := {q.regs with rsp := s.regs.rsp+8}, rip := q.mem.readSize .q s.regs.rsp}

set_option maxHeartbeats 2000000 in
theorem exit_steps (p : Public) (s : Cpu)
    (im : HasImage p.entry s.mem) (live : s.ms = none) (pc : s.rip = addr p.entry 63)
    (apart : CodeApart p.entry s.regs.rcx 8)
    (target : canonical ((storeOffset (computeOffset s)).mem.readSize .q s.regs.rsp) = true) :
    Steps p.entry [event p 63, event p 66 (some (.write, s.regs.rcx, 8)), event p 69,
      event p 71 (some (.read, s.regs.rsp, 8))] s (succeeded s) := by
  let q := computeOffset s
  let u := storeOffset q
  let t := successStatus u
  have qpc : q.rip = addr p.entry 66 := by
    change s.rip + 3#64 = _
    rw [pc]
    exact addr_add _ 63 3
  have upc : u.rip = addr p.entry 69 := by
    change q.rip + 3#64 = _
    rw [qpc]
    exact addr_add _ 66 3
  have tpc : t.rip = addr p.entry 71 := by
    change u.rip + 2#64 = _
    rw [upc]
    exact addr_add _ 69 2
  have im' : HasImage p.entry u.mem := image_write _ _ _ _ .q im apart
  refine nextAt 63 ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩ (by decide) im live pc
    (by decide) (by decide +kernel) (u := q) (computeOffset_step s live) ?_
  refine nextAt (s := q) 66 ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8), 3⟩
    (by decide) im live qpc (by decide) (by decide +kernel) (u := u) (storeOffset_step q live) ?_
  refine nextAt (s := u) 69 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) im' live upc (by decide) (by decide +kernel) (u := t) (successStatus_step u live) ?_
  exact nextAt (s := t) 71 ⟨.ret, 1⟩ (by decide) im' live tpc (by decide) (by decide +kernel)
    (retireReturn t live target) (.nil _)

end Quic.AllocSlot.X86_64
