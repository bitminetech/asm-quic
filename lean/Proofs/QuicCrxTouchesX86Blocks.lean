import Proofs.QuicCrxTouchesX86Decode

namespace Quic.CrxTouches.X86_64
open X86

def move (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

def flagsAt (s : Cpu) (f : Flags) (pc : Val) : Cpu :=
  {s with flags := f, rip := pc}

def memAt (s : Cpu) (m : Mem) (pc : Val) : Cpu :=
  {s with mem := m, rip := pc}

theorem addr_add (b : Val) (m n : Nat) :
    addr b m + BitVec.ofNat 64 n = addr b (m+n) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem appendSteps {base : Val} {s t u : Cpu} {head tail : List Nat}
    (first : Steps base head s t) (rest : Steps base tail t u) :
    Steps base (head ++ tail) s u := by
  induction first with
  | nil => exact rest
  | next atPC live fetched _ ih => exact .next atPC live fetched (ih rest)

theorem stepAt {base : Val} {s t u : Cpu} {tail : List Nat} (site : Nat) (i : Instr)
    (imageLoaded : HasImage base s.mem) (running : s.ms = none) (atPC : s.rip = addr base site)
    (bound : site < 2^64) (decoded : decode (image.drop site) = some i)
    (outcome : step i s = t) (rest : Steps base tail t u) : Steps base (site :: tail) s u :=
  .next atPC running (fetchAt base s site i imageLoaded atPC bound decoded) (outcome.symm ▸ rest)

theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem load (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Val))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView]

theorem store (s : Cpu) (src b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some b, disp := disp}) (.reg src), n⟩ s =
      memAt s (s.mem.writeSize .q (s.regs.get b + (↑disp : Val)) (s.regs.get src))
        (s.rip + BitVec.ofNat 64 n) := by
  simp [memAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeMem, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem lea (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.lea .q d {base := some b, disp := disp}, n⟩ s =
      move s d (s.regs.get b + (↑disp : Val)) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.offset, Value.writeView]

def clear (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask]

def testCount (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  flagsAt q (Flags.logic .q s.regs.rcx af q.flags) (q.rip+3)

theorem test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = testCount s := by
  simp [testCount, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
    allOnes]

theorem testZero (s : Cpu) : Cc.eval .e (testCount s).flags = (s.regs.rcx == 0) := by
  simp [testCount, flagsAt, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
    Size.mask, allOnes]

theorem compareMemory (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get d)
        (s.mem.readSize .q (s.regs.get b + (↑disp : Val))) s.flags)
        (s.rip + BitVec.ofNat 64 n) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem carry (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

private theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b f).cf && !(Flags.sub .q a b f).zf) = _
  have less : (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := carry a b f
  have same : a = b ↔ a.toNat = b.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [less, zeroFlag]
  apply Bool.eq_iff_iff.mpr
  simp [same]; omega

theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg .rcx), 3⟩ s =
      move (flagsAt s (Flags.dec .q s.regs.rcx s.flags) (s.rip+3)) .rcx (s.regs.rcx-1) (s.rip+3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.subResult]

theorem incrementResult (s : Cpu) (live : s.ms = none) (zero : s.regs.rax = 0) :
    step ⟨.un .inc .d (.reg .rax), 2⟩ s =
      move (flagsAt s (Flags.inc .d 0 s.flags) (s.rip+2)) .rax 1 (s.rip+2) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, Flags.addResult]

theorem jumpTaken (s : Cpu) (live : s.ms = none) (c : Cc) (disp tgt : Val)
    (yes : c.eval s.flags = true) (target : s.rip + 2#64 + disp = tgt)
    (valid : canonical tgt = true) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, yes, Cpu.setRipChecked, target, valid]

theorem jumpSkipped (s : Cpu) (live : s.ms = none) (c : Cc) (disp tgt : Val)
    (no : c.eval s.flags = false) (target : s.rip + 2#64 = tgt) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, no, Cpu.setRip, target]

theorem returnToCaller (s : Cpu) (live : s.ms = none)
    (pc : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, pc, Value.writeView]

end Quic.CrxTouches.X86_64
