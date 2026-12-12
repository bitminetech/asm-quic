import Proofs.QuicAllocSlotX86Header

namespace Quic.AllocSlot.X86_64

open X86 Registered
set_option linter.unusedSimpArgs false

def decStride (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.sub .q s.regs.rdx 8 s.flags) (s.rip+4))
    .rdx (s.regs.rdx-8) (s.rip+4)

theorem decStride_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.imm 8), 4⟩ s = decStride s := by
  simp [decStride, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes64, Flags.subResult]

def zeroWord (s : Cpu) : Cpu :=
  writeAt s (s.mem.writeSize .q (s.regs.r8+s.regs.rdx) 0) (s.rip+8)

theorem zeroWord_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r8, index := some .rdx}) (.imm 0), 8⟩ s = zeroWord s := by
  simp [zeroWord, writeAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Value.trunc, Size.mask, Scale.toVal]

def checkStride (s : Cpu) : Cpu :=
  flagsAt s (Flags.sub .q s.regs.rdx 8 s.flags) (s.rip+4)

theorem checkStride_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩ s = checkStride s := by
  simp [checkStride, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Value.trunc, Size.mask, allOnes64]

theorem checkStride_zero (s : Cpu) : (checkStride s).flags.zf = (s.regs.rdx == 8) := by
  simp only [checkStride, flagsAt, Flags.sub, Flags.fromResult, Flags.subResult,
    Value.isZero, Value.trunc, Size.mask, allOnes64]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  simp only [show (18446744073709551615 : Val) = BitVec.allOnes 64 from rfl,
    BitVec.and_allOnes]
  change s.regs.rdx - 8#64 = 0#64 ↔ s.regs.rdx = 8#64
  bv_omega

def clearedWord (base : Val) (s : Cpu) (last : Bool) : Cpu :=
  let q := checkStride (zeroWord (decStride s))
  {q with rip := addr base (if last then 63 else 45)}

set_option maxHeartbeats 2000000 in
theorem clear_steps (p : Public) (s : Cpu) (last : Bool)
    (im : HasImage p.entry s.mem) (live : s.ms = none) (pc : s.rip = addr p.entry 45)
    (apart : CodeApart p.entry (s.regs.r8+(s.regs.rdx-8)) 8)
    (done : (s.regs.rdx-8 == 8) = last) (canon : canonical (addr p.entry 45) = true) :
    Steps p.entry [event p 45, event p 49 (some (.write, s.regs.r8+(s.regs.rdx-8), 8)),
      event p 57, event p 61] s (clearedWord p.entry s last) := by
  let q := decStride s
  let u := zeroWord q
  let t := checkStride u
  have qpc : q.rip = addr p.entry 49 := by
    change s.rip + 4#64 = _
    rw [pc]
    exact addr_add _ 45 4
  have upc : u.rip = addr p.entry 57 := by
    change q.rip + 8#64 = _
    rw [qpc]
    exact addr_add _ 49 8
  have tpc : t.rip = addr p.entry 61 := by
    change u.rip + 4#64 = _
    rw [upc]
    exact addr_add _ 57 4
  have im' : HasImage p.entry u.mem := image_write _ _ _ _ .q im apart
  refine nextAt 45 ⟨.bin .sub .q (.reg .rdx) (.imm 8), 4⟩ (by decide) im live pc
    (by decide) (by decide +kernel) (u := q) (decStride_step s live) ?_
  refine nextAt (s := q) 49 ⟨.mov .q (.mem {base := some .r8, index := some .rdx}) (.imm 0), 8⟩
    (by decide) im live qpc (by decide) (by decide +kernel) (u := u) (zeroWord_step q live) ?_
  refine nextAt (s := u) 57 ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩
    (by decide) im' live upc (by decide) (by decide +kernel) (u := t) (checkStride_step u live) ?_
  refine nextAt (s := t) 61 ⟨.jcc .ne (-18), 2⟩
    (by decide) im' live tpc (by decide) (by decide +kernel) ?_ (.nil _)
  have zero : t.flags.zf = last := (checkStride_zero u).trans done
  cases last
  · apply branchTaken t live .ne (-18) _ (by simp [Cc.eval, zero]) _ canon
    rw [tpc]
    unfold addr
    bv_omega
  · apply branchSkipped t live .ne (-18) _ (by simp [Cc.eval, zero])
    rw [tpc]
    exact addr_add _ 61 2

end Quic.AllocSlot.X86_64
