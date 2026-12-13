import Proofs.QuicDerWrapX86_64Loop

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline

set_option linter.unusedSimpArgs false

def sourceWord (v : Cpu) : Word := v.mem.readSize .q (v.regs.rsi + 16)
def destinationWord (v : Cpu) : Word := v.mem.readSize .q (v.regs.rsi + 24)
def countWord (v : Cpu) : Word := v.mem.readSize .q (v.regs.rsi + 8)
def tagWord (v : Cpu) : Word := (v.mem.read v.regs.rsi).zeroExtend 64

def argumentsTrace (base a : Word) : List Access :=
  [readAt base 0 4 (a + 16) 8, readAt base 4 4 (a + 24) 8,
    readAt base 8 4 (a + 8) 8, readAt base 12 3 a 1]

def afterArguments (base : Word) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi + sourceWord s,
                                rdx := s.regs.rdx + destinationWord s,
                                r8 := countWord s,
                                r9 := Value.writeView .b s.regs.r9 (tagWord s)}
          flags := Flags.add .q s.regs.rdx (destinationWord s)
            (Flags.add .q s.regs.rdi (sourceWord s) s.flags)
          rip := atOffset base 15}

theorem argumentsFrame (base : Word) (s : Cpu) : CoreFrame s (afterArguments base s) :=
  ⟨rfl, rfl⟩

theorem readArguments (pc : s.cpu.rip = atOffset base 0)
    (away : ∀ i < 111, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none) :
    Segment base resume s (argumentsTrace base s.cpu.regs.rsi)
      {s with cpu := afterArguments base s.cpu} := by
  let v := s.cpu
  let a := {v with regs := {v.regs with rdi := v.regs.rdi + sourceWord v},
                   flags := Flags.add .q v.regs.rdi (sourceWord v) v.flags,
                   rip := atOffset base 4}
  let b := {a with regs := {a.regs with rdx := v.regs.rdx + destinationWord v},
                   flags := Flags.add .q v.regs.rdx (destinationWord v) a.flags,
                   rip := atOffset base 8}
  let c := {b with regs := {b.regs with r8 := countWord v}, rip := atOffset base 12}
  have first : X86.step (inst ⟨0, by decide⟩) v = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask,
      Flags.addResult, a, v, sourceWord, pc, offsetAdvance]
  have second : X86.step (inst ⟨1, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask,
      Flags.addResult, a, b, v, destinationWord, offsetAdvance]
  have third : X86.step (inst ⟨2, by decide⟩) b = c := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask,
      a, b, c, v, countWord, offsetAdvance]
  have fourth : X86.step (inst ⟨3, by decide⟩) c = afterArguments base v := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.readSize, Mem.readN,
      a, b, c, v, tagWord, afterArguments, offsetAdvance]
  unfold argumentsTrace
  refine advance ⟨0, by decide⟩ img pc (away 0 (by decide)) live first ?_ ?_
  · simp [observe, inst, encodings, readAt, pc, Ea.addr, Ea.offset, Regs.get]
  refine advance (s := {s with cpu := a}) ⟨1, by decide⟩ img rfl (away 4 (by decide)) live second ?_ ?_
  · simp [observe, inst, encodings, readAt, a, v, Ea.addr, Ea.offset, Regs.get]
  refine advance (s := {s with cpu := b}) ⟨2, by decide⟩ img rfl (away 8 (by decide)) live third ?_ ?_
  · simp [observe, inst, encodings, readAt, b, a, v, Ea.addr, Ea.offset, Regs.get]
  refine advance (s := {s with cpu := c}) ⟨3, by decide⟩ img rfl (away 12 (by decide)) live fourth ?_ (.atEnd _)
  · simp [observe, inst, encodings, readAt, c, b, a, v, Ea.addr, Ea.offset, Regs.get]

def tagStored (base : Word) (s : Cpu) : Cpu :=
  {s with mem := s.mem.write s.regs.rdx (s.regs.r9.setWidth 8),
          regs := {s.regs with r10 := s.regs.rdx, rdx := s.regs.rdx + 1},
          flags := Flags.inc .q s.regs.rdx s.flags, rip := atOffset base 24}

theorem tagStoreFrame (base : Word) (s : Cpu) : CoreFrame s (tagStored base s) :=
  ⟨rfl, rfl⟩

theorem storeTag (pc : s.cpu.rip = atOffset base 15)
    (away : ∀ i < 111, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none)
    (apart : ∀ i < image.length, s.cpu.regs.rdx ≠ atOffset base i) :
    Segment base resume s [writeAt base 15 3 s.cpu.regs.rdx 1, plain base 18 3, plain base 21 3]
      {s with cpu := tagStored base s.cpu} := by
  let v := s.cpu
  let a := {v with mem := v.mem.write v.regs.rdx (v.regs.r9.setWidth 8), rip := atOffset base 18}
  let b := {a with regs := {a.regs with r10 := v.regs.rdx}, rip := atOffset base 21}
  have first : X86.step (inst ⟨4, by decide⟩) v = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, Mem.writeSize, Mem.writeN,
      a, v, pc, offsetAdvance, BitVec.and_allOnes]
    congr 1
    bv_decide
  have second : X86.step (inst ⟨5, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, qMask, a, b, v, offsetAdvance]
  have third : X86.step (inst ⟨6, by decide⟩) b = tagStored base v := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult, Flags.inc,
      a, b, v, tagStored, offsetAdvance]
  have imgA : Image base {s with cpu := a} := preserveImage img apart _
  refine advance ⟨4, by decide⟩ img pc (away 15 (by decide)) live first ?_ <|
    advance (s := {s with cpu := a}) ⟨5, by decide⟩ imgA rfl (away 18 (by decide)) live second rfl <|
    advance (s := {s with cpu := b}) ⟨6, by decide⟩ imgA rfl (away 21 (by decide)) live third rfl <|
    .atEnd _
  simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]

end Quic.DerWrap.X86_64
