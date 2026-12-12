import Proofs.QuicStreamCreditX86_64
import Proofs.QuicStreamCreditArithmetic

namespace Quic.StreamCredit.X86_64

open X86 Baseline

set_option linter.unusedSimpArgs false

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      bv_omega
    rw [equality]
    exact apart (i+1) (by omega)

def move (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

def flagsAt (s : Cpu) (f : Flags) (pc : Val) : Cpu :=
  {s with flags := f, rip := pc}

def memAt (s : Cpu) (m : Mem) (pc : Val) : Cpu :=
  {s with mem := m, rip := pc}

theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem load (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Val))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView]
  try (cases d <;> rfl)

theorem store (s : Cpu) (src b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some b, disp := disp}) (.reg src), n⟩ s =
      memAt s (s.mem.writeSize .q (s.regs.get b + (↑disp : Val)) (s.regs.get src))
        (s.rip + BitVec.ofNat 64 n) := by
  simp [memAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeMem, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

theorem mov (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg b), n⟩ s =
      move s d (s.regs.get b) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, allOnes]
  try (cases d <;> rfl)

theorem cmp (s : Cpu) (a b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), n⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags)
        (s.rip + BitVec.ofNat 64 n) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes]


theorem address_add (b : Val) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem compareZero (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  bv_omega

def pcAt (s : Cpu) (pc : Address) : Cpu := {s with rip := pc}

theorem branch (s : Cpu) (cc : Cc) (d : Int) (n : Nat) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 n + (↑d : Val)) = true) :
    step ⟨.jcc cc d, n⟩ s =
      pcAt s (s.rip + BitVec.ofNat 64 n +
        if cc.eval s.flags then (↑d : Val) else 0) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, pcAt]
  split <;> first | simp [Cpu.setRipChecked, canonicalTarget, Cpu.setRip, live] | rfl

theorem memCmp (s : Cpu) (base : GPR) (disp imm : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some base, disp := disp}) (.imm imm), n⟩ s =
      flagsAt s (Flags.sub .q (s.mem.readSize .q (s.regs.get base + (↑disp : Val)))
        ((↑imm : Val)) s.flags) (s.rip + BitVec.ofNat 64 n) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes]

theorem immMov (s : Cpu) (dst : GPR) (imm : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.imm imm), n⟩ s =
      move s dst ((↑imm : Val)) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

def logicFlags (s : Cpu) (value : Word) : Flags := Flags.logic .q value s.undefBit.1 s.flags

theorem test (s : Cpu) (dst : GPR) (imm : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg dst) (.imm imm), n⟩ s =
      flagsAt s.undefBit.2 (logicFlags s (s.regs.get dst &&& (↑imm : Val)))
        (s.rip + BitVec.ofNat 64 n) := by
  simp [logicFlags, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]

theorem logicZero (s : Cpu) (a : Word) : (logicFlags s a).zf = (a == 0) := by
  simp [logicFlags, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allOnes]

theorem immOr (s : Cpu) (dst : GPR) (imm : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg dst) (.imm imm), n⟩ s =
      move (flagsAt s.undefBit.2 (logicFlags s (s.regs.get dst ||| (↑imm : Val)))
        (s.rip + BitVec.ofNat 64 n)) dst (s.regs.get dst ||| (↑imm : Val))
        (s.rip + BitVec.ofNat 64 n) := by
  simp [move, logicFlags, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes, Value.writeView]

theorem add (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), n⟩ s =
      let v := s.regs.get dst + s.regs.get src
      let f := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags
      move (flagsAt s f (s.rip + BitVec.ofNat 64 n)) dst v (s.rip + BitVec.ofNat 64 n) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.addResult]
  try (cases dst <;> rfl)

theorem sub (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg dst) (.reg src), n⟩ s =
      let v := s.regs.get dst - s.regs.get src
      let f := Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags
      move (flagsAt s f (s.rip + BitVec.ofNat 64 n)) dst v (s.rip + BitVec.ofNat 64 n) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.subResult]
  try (cases dst <;> rfl)

def shiftOne (s : Cpu) (dst : GPR) (n : Nat) : Cpu :=
  let (cf, u) := s.undefBit
  let (ofl, v) := u.undefBit
  let (af, x) := v.undefBit
  let res := s.regs.get dst >>> (1 : Nat)
  move (flagsAt x (Flags.shiftFlags .shr .q (s.regs.get dst) res 1 cf ofl af s.flags)
      (s.rip + BitVec.ofNat 64 n)) dst res (s.rip + BitVec.ofNat 64 n)

theorem shr (s : Cpu) (dst : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg dst) (.imm8 1), n⟩ s = shiftOne s dst n := by
  simp [shiftOne, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.shiftCount]
  try (cases dst <;> rfl)

theorem jbe_true (a b : Word) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a ≤ b) := by
  simp only [Cc.eval, carry, compareZero, BitVec.le_def]
  by_cases eq : a = b
  · simp [eq]
  · have diff : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    simp [eq, show (a.toNat < b.toNat) ↔ (a.toNat ≤ b.toNat) by omega]

theorem ja_true (a b : Word) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b < a) := by
  have dual : Cc.eval .a (Flags.sub .q a b f) = !(Cc.eval .be (Flags.sub .q a b f)) := by
    simp only [Cc.eval, Bool.not_or]
  rw [dual, jbe_true]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.le_def, BitVec.lt_def]

theorem keepImage {base p value : Val} {m : Mem} (h : HasImage base m)
    (apart : ∀ i < 8, ∀ j < image.length, address p i ≠ address base j) :
    HasImage base (m.writeSize .q p value) := by
  intro i hi
  unfold Mem.writeSize
  rw [writeN_other, h i hi]
  intro j hj
  exact (apart j hj i hi).symm

end Quic.StreamCredit.X86_64
