import Expected.QuicSetLossTimerRFCX86_64Clock

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)

set_option maxRecDepth 4096

private theorem fetchOffset (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (h : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = image) (exactInstr : decode (image.drop off) = some i) :
    fetch base s = some i := by
  unfold fetch
  rw [loaded, pc]
  have cancels : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem clock_load_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = statusAt base true 19 → memoryImage base s.mem = image →
    ∃ t, Fetched base s [(base + 396, some (s.regs.rsp + 16, 8), none)] t ∧
      t.rip = base + 401 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rcx := s.mem.readSize .q (s.regs.rsp + 16)} ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img
  have loc : s.rip = base + 396 := pc
  let t : Cpu := {s with rip := base + 401, regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp + 16)}}
  let instruction : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
  have stepEq : step instruction s = t := by
    simp [instruction, t, loc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have read := fetchOffset base s 396 instruction (by decide) loc img (by decide)
  have ran : Fetched base s [observe instruction s] t := .next live read (stepEq.symm ▸ .done t)
  have event : observe instruction s = (base + 396, some (s.regs.rsp + 16, 8), none) := by
    simp [instruction, observe, Quic.PTOPeriod.X86_64.observe, loc, Ea.addr, Ea.offset, Regs.get]
  exact ⟨t, event ▸ ran, rfl, live, rfl, rfl, rfl⟩

theorem clock_load_equal : ClockLoadExpected := by
  intro base s live pc img
  obtain ⟨t, run, pc, alive, mem, regs, _⟩ := clock_load_with_ambient base s live pc img
  exact ⟨t, run, pc, alive, mem, regs⟩

theorem anti_commit_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = clampAt base true 15 → memoryImage base s.mem = image →
    ∃ t, Fetched base s [(base + 419, none, none)] t ∧ t.rip = base + 422 ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = {s.regs with r12 := s.regs.rax} ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img
  have loc : s.rip = base + 419 := pc
  let t : Cpu := {s with rip := base + 422, regs := {s.regs with r12 := s.regs.rax}}
  let instruction : Instr := ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  have stepEq : step instruction s = t := by
    simp [instruction, t, loc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, BitVec.add_assoc]
  have read := fetchOffset base s 419 instruction (by decide) loc img (by decide)
  have ran : Fetched base s [observe instruction s] t := .next live read (stepEq.symm ▸ .done t)
  have event : observe instruction s = (base + 419, none, none) := by
    simp [instruction, observe, Quic.PTOPeriod.X86_64.observe, loc]
  exact ⟨t, event ▸ ran, rfl, live, rfl, rfl, rfl⟩

theorem anti_commit_equal : AntiCommitExpected := by
  intro base s live pc img
  obtain ⟨t, run, atPC, alive, mem, regs, _⟩ := anti_commit_with_ambient base s live pc img
  exact ⟨t, run, atPC, alive, mem, regs⟩

end Quic.SetLossTimer.RFC9002.X86_64
