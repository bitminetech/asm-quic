import Proofs.QuicLayoutX86Short
import Proofs.QuicLayoutArithmetic

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive BeforeReturn (base : Address) : Cpu → List Observation → Cpu → Prop where
  | nil (s : Cpu) : BeforeReturn base s [] s
  | next {s t : Cpu} {instruction : Instr} {trace : List Observation}
      (live : s.ms = none) (fetched : fetch base s = some instruction)
      (continues : instruction.op ≠ .ret)
      (remaining : BeforeReturn base (step instruction s) trace t) :
      BeforeReturn base s (observe s instruction :: trace) t

theorem BeforeReturn.atOffset {base : Address} {s t : Cpu} {instruction : Instr} (off : Nat)
    (scope : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) = some instruction)
    (ordinary : instruction.op ≠ .ret) (effect : step instruction s = t) :
    BeforeReturn base s [observe s instruction] t := by
  have fetched := (fetchAt scope pc fits).trans decoded
  apply BeforeReturn.next live fetched ordinary
  rw [effect]
  exact BeforeReturn.nil t

theorem BeforeReturn.join {base : Address} {s t u : Cpu} {xs ys}
    (first : BeforeReturn base s xs t) (second : BeforeReturn base t ys u) :
    BeforeReturn base s (xs ++ ys) u := by
  induction first with
  | nil => exact second
  | next live fetched ordinary _ ih => exact BeforeReturn.next live fetched ordinary (ih second)

theorem BeforeReturn.thenReturn {base : Address} {s t u : Cpu} {xs ys}
    (first : BeforeReturn base s xs t) (second : Fetched base t ys u) :
    Fetched base s (xs ++ ys) u := by
  induction first with
  | nil => exact second
  | next live fetched ordinary _ ih => exact Fetched.next live fetched ordinary (ih second)

theorem returnAt {base : Address} {s : Cpu} (off : Nat)
    (scope : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) = some ⟨.ret,1⟩)
    (canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Fetched base s [observe s ⟨.ret,1⟩]
      ((s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)) := by
  have run := Fetched.ret live ((fetchAt scope pc fits).trans decoded) rfl
  have equality : step ⟨.ret,1⟩ s =
      (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, Cpu.setReg,
      Cpu.setRip, canonicalTarget, Value.writeView]
  rwa [equality] at run

theorem memCmp (s : Cpu) (base : GPR) (off : Address) (rhs : Operand) (len : Nat)
    (live : s.ms = none) (rhsNoMem : rhs.isMem = false) :
    step ⟨.bin .cmp .q (.mem {base := some base, disp := off}) rhs, len⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get base + off))
        (s.readOperand .q (s.rip + BitVec.ofNat 64 len) rhs) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  cases rhs with
  | mem => simp [Operand.isMem] at rhsNoMem
  | reg | imm =>
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]

theorem regCmp (s : Cpu) (left : GPR) (rhs : Operand) (len : Nat)
    (live : s.ms = none) (rhsNoLock : rhs.locked = false) :
    step ⟨.bin .cmp .q (.reg left) rhs, len⟩ s =
      (s.setFlags (Flags.sub .q (s.regs.get left)
        (s.readOperand .q (s.rip + BitVec.ofNat 64 len) rhs) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, rhsNoLock, BitVec.and_allOnes]
  rw [show s.regs.get left &&& 18446744073709551615#64 = s.regs.get left from BitVec.and_allOnes]

theorem conditional (s : Cpu) (cc : Cc) (disp : Address) (len : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s =
      s.setRip (if cc.eval s.flags then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target]
  split <;> simp [Cpu.setRip, live]

theorem regLoad (s : Cpu) (d b : GPR) (offset : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := offset}), len⟩ s =
      (s.setReg .q d (s.mem.readSize .q (s.regs.get b + offset))).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Ea.addr, Ea.offset]

theorem regMove (s : Cpu) (d r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg r), len⟩ s =
      (s.setReg .q d (s.regs.get r)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask, BitVec.and_allOnes]
  rw [show s.regs.get r &&& 18446744073709551615#64 = s.regs.get r from BitVec.and_allOnes]

theorem regImmediate (s : Cpu) (sz : Size) (d : GPR) (value : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.mov sz (.reg d) (.imm value), len⟩ s =
      (s.setReg sz d (Value.trunc sz value)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand]

theorem cmpCarry (a b : Address) (old : Flags) :
    (Flags.sub .q a b old).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

theorem cmpZero (a b : Address) (old : Flags) :
    (Flags.sub .q a b old).zf = decide (a = b) := by
  have h : (a - b) &&& 18446744073709551615#64 = a - b := BitVec.and_allOnes
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask, h]
  change (((a - b) &&& 18446744073709551615#64) &&& 18446744073709551615#64 == 0) = _
  rw [h, h]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem cmpBelow (a b : Address) (old : Flags) :
    Cc.eval .b (Flags.sub .q a b old) = decide (a.toNat < b.toNat) :=
  cmpCarry a b old

theorem cmpNotBelow (a b : Address) (old : Flags) :
    Cc.eval .ae (Flags.sub .q a b old) = decide (b.toNat ≤ a.toNat) := by
  change (!(Flags.sub .q a b old).cf) = _
  rw [cmpCarry]
  by_cases below : a.toNat < b.toNat
  · simp [below, show ¬b.toNat ≤ a.toNat by omega]
  · simp [below, Nat.le_of_not_gt below]

theorem cmpAbove (a b : Address) (old : Flags) :
    Cc.eval .a (Flags.sub .q a b old) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b old).cf && !(Flags.sub .q a b old).zf) = _
  rw [cmpCarry, cmpZero]
  by_cases same : a = b
  · subst b
    simp
  · have unequal : a.toNat ≠ b.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases below : a.toNat < b.toNat
    · simp [below, show ¬b.toNat < a.toNat by omega]
    · simp [below, same, show b.toNat < a.toNat by omega]

theorem cmpEqual (a b : Address) (old : Flags) :
    Cc.eval .e (Flags.sub .q a b old) = decide (a = b) :=
  cmpZero a b old

theorem cmpNotEqual (a b : Address) (old : Flags) :
    Cc.eval .ne (Flags.sub .q a b old) = decide (a ≠ b) := by
  change (!(Flags.sub .q a b old).zf) = _
  rw [cmpZero, decide_not]

theorem testRegs (s : Cpu) (left right : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg left) (.reg right), len⟩ s =
      ((s.undefBit.2).setFlags
        (Flags.logic .q (s.regs.get left &&& s.regs.get right) s.undefBit.1 s.flags)).setRip
          (s.rip + BitVec.ofNat 64 len) := by
  have h (r : GPR) : s.regs.get r &&& 18446744073709551615#64 = s.regs.get r := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, h]
  rw [show (s.regs.get left &&& s.regs.get right) &&& 18446744073709551615#64 = _ from BitVec.and_allOnes]

theorem testEqual (a b : Address) (undef : Bool) (flags : Flags) :
    Cc.eval .e (Flags.logic .q (a &&& b) undef flags) = decide (a &&& b = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]

theorem testNotEqual (a b : Address) (undef : Bool) (flags : Flags) :
    Cc.eval .ne (Flags.logic .q (a &&& b) undef flags) = decide (a &&& b ≠ 0) := by
  change (!(Cc.eval .e (Flags.logic .q (a &&& b) undef flags))) = _
  rw [testEqual, decide_not]

theorem readRegQ (s : Cpu) (r : GPR) (next : Address) :
    s.readOperand .q next (.reg r) = s.regs.get r := by
  have allOnes : s.regs.get r &&& 18446744073709551615#64 = s.regs.get r := BitVec.and_allOnes
  simp [Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, allOnes]

theorem readImmQ (s : Cpu) (v next : Address) :
    s.readOperand .q next (.imm v) = v := by
  have allOnes : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cpu.readOperand, Value.trunc, Size.mask, allOnes]

/-- A comparison or test followed by its native conditional branch. -/
theorem branchPair {base : Address} {s mid : Cpu} (off after target : Nat)
    (op : Instr) (cc : Cc) (displacement : Address) (len : Nat)
    (code : memoryImage base s.mem = x86Image)
    (start : s.rip = base + BitVec.ofNat 64 off)
    (entryLive : s.ms = none) (midLive : mid.ms = none)
    (midMem : mid.mem = s.mem)
    (midPc : mid.rip = base + BitVec.ofNat 64 (off + op.len))
    (eval : step op s = mid)
    (fall : off + op.len + len = after)
    (jump : BitVec.ofNat 64 after + displacement = BitVec.ofNat 64 target)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 target) = true)
    (offsets : off < 2^64 ∧ off + op.len < 2^64)
    (decoded : decode (x86Image.drop off) = some op)
    (branch : decode (x86Image.drop (off + op.len)) = some ⟨.jcc cc displacement,len⟩)
    (ordinary : op.op ≠ .ret) :
    BeforeReturn base s [observe s op, observe mid ⟨.jcc cc displacement,len⟩]
      (mid.setRip (base + BitVec.ofNat 64 (if cc.eval mid.flags then target else after))) := by
  have left := BeforeReturn.atOffset off code entryLive start offsets.1 decoded ordinary eval
  have finalJump : mid.rip + BitVec.ofNat 64 len + displacement = base + BitVec.ofNat 64 target := by
    rw [midPc, BitVec.add_assoc base, ← BitVec.ofNat_add, fall, BitVec.add_assoc base, jump]
  have finalFall : mid.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 after := by
    rw [midPc, BitVec.add_assoc base, ← BitVec.ofNat_add, fall]
  have right : BeforeReturn base mid [observe mid ⟨.jcc cc displacement,len⟩]
      (mid.setRip (base + BitVec.ofNat 64 (if cc.eval mid.flags then target else after))) := by
    apply BeforeReturn.atOffset (off + op.len) (by rw [midMem]; exact code)
      midLive midPc offsets.2 branch (by intro impossible; cases impossible)
    rw [conditional _ _ _ _ midLive (by rw [finalJump]; exact canonicalTarget), finalJump, finalFall]
    split <;> rfl
  exact left.join right

end Quic.Layout.X86_64
