import Proofs.QuicActionX86_64Walk

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def next0 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rdi + 16)},
    rip := address k.entry 4}

theorem step0 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 0) :
    Walk k [readAt k.entry 0 4 (s.regs.rdi + 16)] s (next0 k s) := by
  refine single sc rd 0 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next0, pc, address]

def next4 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r8 := s.mem.readSize .q s.regs.rdi},
    rip := address k.entry 7}

theorem step4 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 4) :
    Walk k [readAt k.entry 4 3 s.regs.rdi] s (next4 k s) := by
  refine single sc rd 4 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next4, pc, address]

def next7 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := s.regs.rcx + 24},
    rip := address k.entry 11}

theorem step7 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 7) :
    Walk k [ordinary k.entry 7 4] s (next7 k s) := by
  refine single sc rd 7 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next7, pc, address]

def next11 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r8 := s.regs.r8 - s.regs.rax},
    flags := Flags.sub .q s.regs.r8 s.regs.rax s.flags,
    rip := address k.entry 14}

theorem step11 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 11) :
    Walk k [ordinary k.entry 11 3] s (next11 k s) := by
  refine single sc rd 11 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next11, pc, address]

def next14 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsi + 8)},
    rip := address k.entry 18}

theorem step14 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 14) :
    Walk k [readAt k.entry 14 4 (s.regs.rsi + 8)] s (next14 k s) := by
  refine single sc rd 14 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next14, pc, address]

def next18 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .q s.regs.r8 s.regs.r9 s.flags,
    rip := address k.entry 21}

theorem step18 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 18) :
    Walk k [ordinary k.entry 18 3] s (next18 k s) := by
  refine single sc rd 18 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next18, pc, address]

def next21 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    rip := address k.entry (if s.flags.cf then 78 else 23)}

theorem step21 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 21) :
    Walk k [ordinary k.entry 21 2] s (next21 k s) := by
  refine single sc rd 21 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · have dest := sc.canonicalPC 78 (by decide)
    unfold address at dest
    cases flag : s.flags.cf <;>
      simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next21, pc, address, dest, flag]

def next23 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r10 := s.mem.readSize .q s.regs.rsi},
    rip := address k.entry 26}

theorem step23 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 23) :
    Walk k [readAt k.entry 23 3 s.regs.rsi] s (next23 k s) := by
  refine single sc rd 23 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next23, pc, address]

def next26 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r11 := s.regs.rdi + s.regs.rax},
    rip := address k.entry 30}

theorem step26 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 26) :
    Walk k [ordinary k.entry 26 4] s (next26 k s) := by
  refine single sc rd 26 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next26, pc, address]

def next30 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q s.regs.r11 s.regs.r9,
    rip := address k.entry 33}

theorem step30 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 30) :
    Walk k [writeAt k.entry 30 3 s.regs.r11] s (next30 k s) := by
  refine single sc rd 30 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next30, pc, address]

def next33 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.r11 + 8) s.regs.r10,
    rip := address k.entry 37}

theorem step33 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 33) :
    Walk k [writeAt k.entry 33 4 (s.regs.r11 + 8)] s (next33 k s) := by
  refine single sc rd 33 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next33, pc, address]

def next37 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r8 := s.regs.rcx + s.regs.r9},
    rip := address k.entry 41}

theorem step37 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 37) :
    Walk k [ordinary k.entry 37 4] s (next37 k s) := by
  refine single sc rd 37 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next37, pc, address]

def next41 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r11 := s.regs.r11 + 16},
    flags := Flags.add .q s.regs.r11 16 s.flags,
    rip := address k.entry 45}

theorem step41 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 41) :
    Walk k [ordinary k.entry 41 4] s (next41 k s) := by
  refine single sc rd 41 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next41, pc, address]

def next45 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r9 := s.regs.r9 - 16},
    flags := Flags.sub .q s.regs.r9 16 s.flags,
    rip := address k.entry 49}

theorem step45 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 45) :
    Walk k [ordinary k.entry 45 4] s (next45 k s) := by
  refine single sc rd 45 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next45, pc, address]

def next49 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    rip := address k.entry (if s.flags.zf then 68 else 51)}

theorem step49 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 49) :
    Walk k [ordinary k.entry 49 2] s (next49 k s) := by
  refine single sc rd 49 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · have dest := sc.canonicalPC 68 (by decide)
    unfold address at dest
    cases flag : s.flags.zf <;>
      simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next49, pc, address, dest, flag]

def next51 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q s.regs.r11 0,
    rip := address k.entry 58}

theorem step51 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 51) :
    Walk k [writeAt k.entry 51 7 s.regs.r11] s (next51 k s) := by
  refine single sc rd 51 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next51, pc, address]

def next58 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r11 := s.regs.r11 + 8},
    flags := Flags.add .q s.regs.r11 8 s.flags,
    rip := address k.entry 62}

theorem step58 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 58) :
    Walk k [ordinary k.entry 58 4] s (next58 k s) := by
  refine single sc rd 58 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next58, pc, address]

def next62 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with r9 := s.regs.r9 - 8},
    flags := Flags.sub .q s.regs.r9 8 s.flags,
    rip := address k.entry 66}

theorem step62 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 62) :
    Walk k [ordinary k.entry 62 4] s (next62 k s) := by
  refine single sc rd 62 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next62, pc, address]

def next66 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    rip := address k.entry (if s.flags.zf then 68 else 51)}

theorem step66 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 66) :
    Walk k [ordinary k.entry 66 2] s (next66 k s) := by
  refine single sc rd 66 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · have dest := sc.canonicalPC 51 (by decide)
    unfold address at dest
    cases flag : s.flags.zf <;>
      simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next66, pc, address, dest, flag]

def next68 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.rdi + 16) s.regs.r8,
    rip := address k.entry 72}

theorem step68 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 68) :
    Walk k [writeAt k.entry 68 4 (s.regs.rdi + 16)] s (next68 k s) := by
  refine single sc rd 68 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next68, pc, address]

def next72 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q s.regs.rdx s.regs.rax,
    rip := address k.entry 75}

theorem step72 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 72) :
    Walk k [writeAt k.entry 72 3 s.regs.rdx] s (next72 k s) := by
  refine single sc rd 72 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next72, pc, address]

def next75 (k : Registered.Public) (s : Cpu) : Cpu :=
  {Quic.Rd8.X86_64.cleared s with rip := address k.entry 77}

theorem step75 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 75) :
    Walk k [ordinary k.entry 75 2] s (next75 k s) := by
  refine single sc rd 75 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · rw [show op 75 = Quic.Rd8.X86_64.clearStatus by rfl, Quic.Rd8.X86_64.clearRax s rd.live]
    simp [next75, Quic.Rd8.X86_64.cleared, pc, address, BitVec.add_assoc]

def next77 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp + 8},
    rip := k.returnPC}

theorem step77 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 77) :
    Walk k [readAt k.entry 77 1 s.regs.rsp] s (next77 k s) := by
  refine single sc rd 77 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · have ret : s.mem.readSize .q s.regs.rsp = k.returnPC := rd.stack.symm ▸ rd.ret
    rw [show op 77 = Quic.Rd8.X86_64.returnInstruction by rfl, Quic.Rd8.X86_64.ret s rd.live (ret.symm ▸ sc.canonicalRet), ret]
    rfl

def next78 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := 1},
    rip := address k.entry 83}

theorem step78 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 78) :
    Walk k [ordinary k.entry 78 5] s (next78 k s) := by
  refine single sc rd 78 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · simp [op, step, Cpu.stopped, rd.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, Quic.Rd8.X86_64.allOnes, Cc.eval, Scale.toVal,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, next78, pc, address]

def next83 (k : Registered.Public) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp + 8},
    rip := k.returnPC}

theorem step83 {k : Registered.Public} {s : Cpu} (sc : Scope k) (rd : Ready k s)
    (pc : s.rip = address k.entry 83) :
    Walk k [readAt k.entry 83 1 s.regs.rsp] s (next83 k s) := by
  refine single sc rd 83 (by decide) pc ?_ ?_
  · simp [op, observe, pc, ordinary, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  · have ret : s.mem.readSize .q s.regs.rsp = k.returnPC := rd.stack.symm ▸ rd.ret
    rw [show op 83 = Quic.Rd8.X86_64.returnInstruction by rfl, Quic.Rd8.X86_64.ret s rd.live (ret.symm ▸ sc.canonicalRet), ret]
    rfl

end Quic.Action.X86_64
