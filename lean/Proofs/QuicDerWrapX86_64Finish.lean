import Proofs.QuicDerWrapX86_64Header
import Proofs.QuicDerWrapX86_64Loop

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline

def lowStore (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.write s.regs.rdx (s.regs.r8.setWidth 8), rip := atOffset base 71}

def grabEnd (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdx}, rip := atOffset base 77}

def subtractStart (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r10},
          flags := Flags.sub .q s.regs.rax s.regs.r10 s.flags, rip := atOffset base 80}

def addCount (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax + s.regs.r8},
          flags := Flags.add .q s.regs.rax s.regs.r8 s.flags, rip := atOffset base 83}

def afterLength (base : Val) (s : Cpu) : Cpu :=
  addCount base (subtractStart base (grabEnd base (incrementDestination base 74 (lowStore base s))))

def lengthTrace (base dst : Val) : List Access :=
  [writeAt base 68 3 dst 1, plain base 71 3, plain base 74 3,
   plain base 77 3, plain base 80 3]

theorem emitLength (img : Image base s) (pc : s.cpu.rip = atOffset base 68)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (apart : ∀ i < image.length, s.cpu.regs.rdx ≠ atOffset base i) :
    Segment base resume s (lengthTrace base s.cpu.regs.rdx) {s with cpu := afterLength base s.cpu} := by
  let a := lowStore base s.cpu
  let b := incrementDestination base 74 a
  let c := grabEnd base b
  let d := subtractStart base c
  have first : step (inst ⟨19, by decide⟩) s.cpu = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, Size.mask, Mem.writeSize, Mem.writeN, lowStore, a, pc, offsetAdvance]
    congr 1
    bv_decide
  have second : step (inst ⟨20, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult, a, b, lowStore, incrementDestination, offsetAdvance]
  have third : step (inst ⟨21, by decide⟩) b = c := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, a, b, c, lowStore, grabEnd, incrementDestination, offsetAdvance]
  have fourth : step (inst ⟨22, by decide⟩) c = d := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.subResult,
      a, b, c, d, lowStore, grabEnd, incrementDestination, subtractStart, offsetAdvance]
  have fifth : step (inst ⟨23, by decide⟩) d = afterLength base s.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult,
      a, b, c, d, lowStore, grabEnd, incrementDestination, subtractStart, afterLength, addCount, offsetAdvance]
  have nextImg : Image base {s with cpu := a} := preserveImage img apart _
  refine advance ⟨19, by decide⟩ img pc (away 68 (by decide)) live first ?_ <|
    advance (s := {s with cpu := a}) ⟨20, by decide⟩ nextImg rfl (away 71 (by decide)) live second rfl <|
    advance (s := {s with cpu := b}) ⟨21, by decide⟩ nextImg rfl (away 74 (by decide)) live third rfl <|
    advance (s := {s with cpu := c}) ⟨22, by decide⟩ nextImg rfl (away 77 (by decide)) live fourth rfl <|
    advance (s := {s with cpu := d}) ⟨23, by decide⟩ nextImg rfl (away 80 (by decide)) live fifth rfl (.atEnd _)
  simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]

def published (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax, rip := atOffset base 86}

def tested (base : Val) (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r8 s.undefBit.1 s.flags,
                     rip := atOffset base 89}

def loopEntry (base : Val) (s : Cpu) : Cpu :=
  {tested base (published base s) with rip := atOffset base (if s.regs.r8 = 0 then 108 else 91)}

def publicationTrace (base dest : Val) : List Access :=
  [writeAt base 83 3 dest 8, plain base 86 3, plain base 89 2]

theorem publish (img : Image base s) (after : Image base {s with cpu := published base s.cpu})
    (pc : s.cpu.rip = atOffset base 83) (away : ∀ i < 111, atOffset base i ≠ resume)
    (live : s.cpu.ms = none) (canon : canonical (atOffset base 108) = true) :
    Segment base resume s (publicationTrace base s.cpu.regs.rcx) {s with cpu := loopEntry base s.cpu} := by
  let a := published base s.cpu
  let b := tested base a
  have first : step (inst ⟨24, by decide⟩) s.cpu = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, qMask, a, published, pc, offsetAdvance]
  have second : step (inst ⟨25, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Regs.get,
      Value.trunc, Size.mask, qMask, a, b, published, tested, Cpu.undefBit, offsetAdvance]
  have third : step (inst ⟨26, by decide⟩) b = loopEntry base s.cpu := by
    change step ⟨.jcc .e 17, 2⟩ b = _
    have target : atOffset b.rip 2 + 17 = atOffset base 108 := by
      simp [a, b, tested, offset_add, offsetAdvance]
    have can : canonical (atOffset b.rip 2 + 17) = true := by rwa [target]
    rw [branch b 2 .e 17 live can, target]
    simp [Cc.eval, b, a, loopEntry, tested, published, offset_add, Flags.logic, Flags.fromResult,
      Value.isZero, Value.trunc, Size.mask, qMask]
    split <;> rfl
  refine advance ⟨24, by decide⟩ img pc (away 83 (by decide)) live first ?_ <|
    advance (s := {s with cpu := a}) ⟨25, by decide⟩ after rfl (away 86 (by decide)) live second rfl <|
    advance (s := {s with cpu := b}) ⟨26, by decide⟩ after rfl (away 89 (by decide)) live third rfl (.atEnd _)
  simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]

def cleared (base : Val) (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    rip := atOffset base 110}

def retired (resume : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := resume}

private theorem retOp (s : Cpu) (live : s.ms = none)
    (canon : canonical resume = true) (link : s.mem.readSize .q s.regs.rsp = resume) :
    X86.step ⟨.ret, 1⟩ s = retired resume s := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, retired, link, canon, atOffset]
  try rfl

theorem successTail (s : State) (pc : s.cpu.rip = atOffset base 108)
    (away : ∀ i < 111, atOffset base i ≠ resume) (img : Image base s) (live : s.cpu.ms = none)
    (canon : canonical resume = true) (link : s.cpu.mem.readSize .q s.cpu.regs.rsp = resume) :
    Steps base resume s [plain base 108 2, readAt base 110 1 s.cpu.regs.rsp 8]
      {s with cpu := retired resume (cleared base s.cpu)} := by
  let a : State := {s with cpu := cleared base s.cpu}
  have op : X86.step (inst ⟨33, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, cleared, pc, a, Cpu.undefBit, offsetAdvance]
  have rest := stepReturn (s := a) ⟨34, by decide⟩ img rfl (away 110 (by decide)) live
    (retOp a.cpu live canon link) (e := readAt base 110 1 s.cpu.regs.rsp 8) rfl rfl live
  exact (advance ⟨33, by decide⟩ img pc (away 108 (by decide)) live op
    (by simp [observe, inst, encodings, plain, pc]) (.atEnd _)).appendTo rest

end Quic.DerWrap.X86_64
