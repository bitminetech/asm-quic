import Proofs.QuicDerWrapX86_64Prefix

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline

private theorem compareCarry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]

abbrev small (s : Cpu) : Prop := s.regs.r8.toNat < 128
abbrev medium (s : Cpu) : Prop := s.regs.r8.toNat < 256

def compare128 (base : Val) (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 128 s.flags, rip := atOffset base 31}

def selected128 (base : Val) (s : Cpu) : Cpu :=
  {compare128 base s with rip := atOffset base (if small s then 68 else 33)}

def compare256 (base : Val) (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 256 s.flags, rip := atOffset base 40}

def selected256 (base : Val) (s : Cpu) : Cpu :=
  {compare256 base s with rip := atOffset base (if medium s then 62 else 42)}

theorem select128 (img : Image base s) (pc : s.cpu.rip = atOffset base 24)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (canon : canonical (atOffset base 68) = true) :
    Segment base resume s [plain base 24 7, plain base 31 2]
      {s with cpu := selected128 base s.cpu} := by
  have cmp : step (inst ⟨7, by decide⟩) s.cpu = compare128 base s.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc, Size.mask, qMask,
      compare128, pc, offsetAdvance]
  have jumps : step (inst ⟨8, by decide⟩) (compare128 base s.cpu) = selected128 base s.cpu := by
    change step ⟨.jcc .b 35, 2⟩ _ = _
    have target : atOffset (compare128 base s.cpu).rip 2 + 35 = atOffset base 68 := by
      simp [compare128, offset_add, offsetAdvance]
    have hcanon : canonical (atOffset (compare128 base s.cpu).rip 2 + 35) = true := by rwa [target]
    rw [branch (compare128 base s.cpu) 2 .b 35 live hcanon, target]
    simp [Cc.eval, selected128, compare128, compareCarry, small, offset_add]
    split <;> rfl
  refine advance ⟨7, by decide⟩ img pc (away 24 (by decide)) live cmp ?_ <|
    advance (s := {s with cpu := compare128 base s.cpu}) ⟨8, by decide⟩ img rfl
      (away 31 (by decide)) live jumps rfl (.atEnd _)
  simp [observe, inst, encodings, plain, pc]

theorem select256 (img : Image base s) (pc : s.cpu.rip = atOffset base 33)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (canon : canonical (atOffset base 62) = true) :
    Segment base resume s [plain base 33 7, plain base 40 2]
      {s with cpu := selected256 base s.cpu} := by
  have cmp : step (inst ⟨9, by decide⟩) s.cpu = compare256 base s.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc, Size.mask, qMask,
      compare256, pc, offsetAdvance]
  have jumps : step (inst ⟨10, by decide⟩) (compare256 base s.cpu) = selected256 base s.cpu := by
    change step ⟨.jcc .b 20, 2⟩ _ = _
    have target : atOffset (compare256 base s.cpu).rip 2 + 20 = atOffset base 62 := by
      simp [compare256, offset_add, offsetAdvance]
    have hcanon : canonical (atOffset (compare256 base s.cpu).rip 2 + 20) = true := by rwa [target]
    rw [branch (compare256 base s.cpu) 2 .b 20 live hcanon, target]
    simp [Cc.eval, selected256, compare256, compareCarry, medium, offset_add]
    split <;> rfl
  refine advance ⟨9, by decide⟩ img pc (away 33 (by decide)) live cmp ?_ <|
    advance (s := {s with cpu := compare256 base s.cpu}) ⟨10, by decide⟩ img rfl
      (away 40 (by decide)) live jumps rfl (.atEnd _)
  simp [observe, inst, encodings, plain, pc]

def marker128 (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.write s.regs.rdx 129, rip := atOffset base 65}

def incrementDestination (base : Val) (off : Nat) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx + 1}
          flags := Flags.inc .q s.regs.rdx s.flags, rip := atOffset base off}

def mediumTrace (base dst : Val) : List Access :=
  [writeAt base 62 3 dst 1, plain base 65 3]

theorem emitMedium (img : Image base s) (pc : s.cpu.rip = atOffset base 62)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (apart : ∀ i < image.length, s.cpu.regs.rdx ≠ atOffset base i) :
    Segment base resume s (mediumTrace base s.cpu.regs.rdx)
      {s with cpu := incrementDestination base 68 (marker128 base s.cpu)} := by
  have marker : step (inst ⟨17, by decide⟩) s.cpu = marker128 base s.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, Size.mask, Mem.writeSize, Mem.writeN, marker128, pc, offsetAdvance]
  have inc : step (inst ⟨18, by decide⟩) (marker128 base s.cpu) =
      incrementDestination base 68 (marker128 base s.cpu) := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult, marker128, incrementDestination, offsetAdvance]
  refine advance ⟨17, by decide⟩ img pc (away 62 (by decide)) live marker ?_ <|
    advance (s := {s with cpu := marker128 base s.cpu}) ⟨18, by decide⟩
      (preserveImage img apart _) rfl (away 65 (by decide)) live inc rfl (.atEnd _)
  simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]

def marker256 (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.write s.regs.rdx 130, rip := atOffset base 45}

def highSource (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r8}, rip := atOffset base 48}

def highShift (base : Val) (s : Cpu) : Cpu :=
  let (cfU, u) := s.undefBit
  let (ofU, v) := u.undefBit
  let (afU, w) := v.undefBit
  let high := s.regs.r9 >>> (8 : Nat)
  {w with regs := {s.regs with r9 := high}, rip := atOffset base 52
          flags := Flags.shiftFlags .shr .q s.regs.r9 high 8 cfU ofU afU s.flags}

def highStore (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.write (s.regs.rdx + 1) (s.regs.r9.setWidth 8)
          rip := atOffset base 56}

def skipHigh (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx + 2}
          flags := Flags.add .q s.regs.rdx 2 s.flags, rip := atOffset base 60}

def longHeader (base : Val) (s : Cpu) : Cpu :=
  {skipHigh base (highStore base (highShift base (highSource base (marker256 base s)))) with
    rip := atOffset base 68}

def longTrace (base dst : Val) : List Access :=
  [writeAt base 42 3 dst 1, plain base 45 3, plain base 48 4,
   writeAt base 52 4 (dst+1) 1, plain base 56 4, plain base 60 2]

theorem emitLong (img : Image base s) (pc : s.cpu.rip = atOffset base 42)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (canon : canonical (atOffset base 68) = true)
    (apart : ∀ j < 2, ∀ i < image.length, atOffset s.cpu.regs.rdx j ≠ atOffset base i) :
    Segment base resume s (longTrace base s.cpu.regs.rdx)
      {s with cpu := longHeader base s.cpu} := by
  let a := marker256 base s.cpu
  let b := highSource base a
  let c := highShift base b
  let d := highStore base c
  let e := skipHigh base d
  have first : step (inst ⟨11, by decide⟩) s.cpu = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, Size.mask, Mem.writeSize, Mem.writeN, marker256, a, pc, offsetAdvance]
  have second : step (inst ⟨12, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qMask, marker256, highSource, a, b, offsetAdvance]
  have third : step (inst ⟨13, by decide⟩) b = c := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, Flags.shiftCount,
      marker256, highSource, highShift, Cpu.undefBit, a, b, c, offsetAdvance]
  have fourth : step (inst ⟨14, by decide⟩) c = d := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, Mem.writeSize, Mem.writeN,
      marker256, highSource, highShift, highStore, Cpu.undefBit, a, b, c, d, offsetAdvance]
    congr 1
    bv_decide
  have fifth : step (inst ⟨15, by decide⟩) d = e := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult,
      marker256, highSource, highShift, highStore, skipHigh, Cpu.undefBit, a, b, c, d, e, offsetAdvance]
  have sixth : step (inst ⟨16, by decide⟩) e = longHeader base s.cpu := by
    have h : atOffset base 60 + 2#64 + 6#64 = atOffset base 68 := by
      simp [offset_add, offsetAdvance]
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.setRipChecked, Cpu.setRip, skipHigh, highStore, highShift, highSource, marker256,
      Cpu.undefBit, a, b, c, d, e, longHeader]
    rw [h]
    simp [canon]
  have onlyFirst : Image base {s with cpu := a} :=
    preserveImage img (fun i hi => by simpa [atOffset] using apart 0 (by decide) i hi) 130
  have nextImg : Image base {s with cpu := d} :=
    preserveImage onlyFirst (apart 1 (by decide)) ((s.cpu.regs.r8 >>> (8 : Nat)).setWidth 8)
  refine advance ⟨11, by decide⟩ img pc (away 42 (by decide)) live first ?_ <|
    advance (s := {s with cpu := a}) ⟨12, by decide⟩ onlyFirst rfl (away 45 (by decide)) live second rfl <|
    advance (s := {s with cpu := b}) ⟨13, by decide⟩ onlyFirst rfl (away 48 (by decide)) live third rfl <|
    advance (s := {s with cpu := c}) ⟨14, by decide⟩ onlyFirst rfl (away 52 (by decide)) live fourth ?_ <|
    advance (s := {s with cpu := d}) ⟨15, by decide⟩ nextImg rfl (away 56 (by decide)) live fifth rfl <|
    advance (s := {s with cpu := e}) ⟨16, by decide⟩ nextImg rfl (away 60 (by decide)) live sixth rfl (.atEnd _)
  · simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]
  · simp [observe, inst, encodings, writeAt, Ea.addr, Ea.offset, Regs.get,
      c, b, a, highShift, highSource, marker256, Cpu.undefBit]

end Quic.DerWrap.X86_64
