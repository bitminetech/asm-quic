import Proofs.QuicStreamReadARM64Fetch
import Proofs.QuicStreamReadGeometry

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def add (dest lhs rhs : BitVec 5) : Instr :=
  .addSubShift .W64 .ADD (g dest) (g lhs) (g rhs) .LSL 0

def immediate (n : BitVec 5) (value : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (g n) value 0

def cmp (left right : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (g left) (g right) .LSL 0

def byteLoad (dest src : BitVec 5) (off : Word) : Instr :=
  .ldr .W32 .B8 false (g dest) (.Offset (g src) off)

def addImm (d r : BitVec 5) (n : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (g d) (g r) n false

def cbz (r : BitVec 5) (off : Word) : Instr := .cbz .W64 false (g r) off

def advanceTo (base : Address) (i : Nat) (s : CPU) : CPU := s.setPC (site base i)

theorem advance (base : Address) (i : Nat) (s : CPU) (pc : s.pc = site base i) :
    s.advancePC = advanceTo base (i + 1) s := by
  simp [advanceTo, State.advancePC, State.setPC, site, address, pc, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem jumpTo (base : Address) (i j : Nat) (s : CPU) (pc : s.pc = site base i)
    (off : Word) (dest : BitVec.ofNat 64 (4*i) + off = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + off) = advanceTo base j s := by
  simp only [advanceTo, pc, site, address, BitVec.add_assoc, dest]

def armRead (s : CPU) (base : BitVec 5) (off : Word) : Word :=
  s.mem.read64 (reg s base + off)

theorem loadEffect (p : Program) (s : CPU) (dst src : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s src + off) 8 = true) :
    p.evalInst (load dst src off) s =
      (s.writeReg64 (g dst) (armRead s src off)).advancePC := by
  simp [load, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, armRead]

theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem addEffect (p : Program) (s : CPU) (d a b : BitVec 5) :
    p.evalInst (add d a b) s =
      (s.writeReg64 (g d) (reg s a + reg s b)).advancePC := by
  simp [add, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult]

theorem immediateEffect (p : Program) (s : CPU) (d : BitVec 5) (v : BitVec 16) :
    p.evalInst (immediate d v) s = (s.writeReg64 (g d) (v.zeroExtend 64)).advancePC := by
  simp [immediate, Program.evalInst, execInstWithSvc, State.writeReg]

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem cmpEffect (p : Program) (s : CPU) (a b : BitVec 5) :
    p.evalInst (cmp a b) s = (s.setPState (compareFlags (reg s a) (reg s b))).advancePC := by
  simp [cmp, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compareFlags]

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b ≤ a) := by
  have aBound := a.isLt
  have bBound := b.isLt
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.le_def]
  omega

def idle (base : Address) (i : Nat) : Access := ⟨site base i, 4, none, none⟩
def readAt (base : Address) (i : Nat) (a : Address) : Access := ⟨site base i, 4, some (a,8), none⟩
theorem readReg_writeOther {s : CPU} {d q : BitVec 5} {v : Word} (different : q ≠ d) :
    reg (s.writeReg64 (g d) v) q = reg s q := by
  by_cases hd : d = 31#5 <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different, hd]

theorem readReg_writeSame {s : CPU} {d : BitVec 5} {v : Word} (valid : d ≠ 31#5) :
    reg (s.writeReg64 (g d) v) d = v := by
  simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, valid]

theorem stepLoad {base stop : Address} {s : CPU} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = load d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (readable : s.mem.canRead (reg s r + off) 8 = true) :
    Walk base stop [readAt base i (reg s r + off)] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (armRead s r off))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · rw [op]
    simp [observe, load, readAt, evalAddrMode, pc]
  · rw [op, loadEffect _ _ _ _ _ readable]
    exact advance base i _ pc

theorem stepAdd {base stop : Address} {s : CPU} {i : Nat} {d a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = add d a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (reg s a + reg s b))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, add, idle, pc]
  · rw [op, addEffect]
    exact advance base i _ pc

theorem stepImm {base stop : Address} {s : CPU} {i : Nat} {d : BitVec 5} {v : BitVec 16}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = immediate d v)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (v.zeroExtend 64))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, immediate, idle, pc]
  · rw [op, immediateEffect]
    exact advance base i _ pc


@[simp] theorem reg_setPC (s : CPU) (pc : Address) (n : BitVec 5) :
    reg (s.setPC pc) n = reg s n := rfl

@[simp] theorem reg_advanceTo (s : CPU) (base : Address) (i : Nat) (n : BitVec 5) :
    reg (advanceTo base i s) n = reg s n := rfl

def put (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (value : Word) : CPU :=
  advanceTo base i (s.writeReg64 (g r) value)

@[simp] theorem reg_put {s : CPU} {base : Address} {i : Nat} {r : BitVec 5}
    {value : Word} (ok : r ≠ 31#5) : reg (put base i s r value) r = value :=
  readReg_writeSame ok

@[simp] theorem reg_put_other {s : CPU} {base : Address} {i : Nat} {r q : BitVec 5}
    {value : Word} (h : q ≠ r) : reg (put base i s r value) q = reg s q :=
  readReg_writeOther h

@[simp] theorem mem_put (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (value : Word) :
    (put base i s r value).mem = s.mem := rfl

@[simp] theorem pc_put (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (value : Word) :
    (put base i s r value).pc = site base i := rfl

theorem Ready.put {base stop : Address} {s : CPU} (h : Ready base stop s)
    (i : Nat) (r : BitVec 5) (v : Word) : Ready base stop (put base i s r v) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem Ready.advanceTo {base stop : Address} {s : CPU} (h : Ready base stop s)
    (i : Nat) : Ready base stop (advanceTo base i s) :=
  ⟨h.loaded, h.live, h.apart⟩

def flags (base : Address) (i : Nat) (s : CPU) (p : PState) : CPU :=
  advanceTo base i (s.setPState p)

theorem Ready.flags {base stop : Address} {s : CPU} (h : Ready base stop s)
    (i : Nat) (p : PState) : Ready base stop (flags base i s p) :=
  ⟨h.loaded, h.live, h.apart⟩

@[simp] theorem reg_flags (base : Address) (i : Nat) (s : CPU) (p : PState) (r : BitVec 5) :
    reg (flags base i s p) r = reg s r := rfl

theorem stepCmp {base stop : Address} {s : CPU} {i : Nat} {a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = cmp a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (flags base (i+1) s (compareFlags (reg s a) (reg s b))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, cmp, idle, pc]
  · rw [op, cmpEffect]
    exact advance base i _ pc

theorem stepCond {base stop : Address} {s : CPU} {i j : Nat} {cc : CondCode} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .bCond cc delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (if ConditionHolds cc s.pstate then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc + delta) else s.advancePC) = _
    by_cases branch : ConditionHolds cc s.pstate
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepBranch {base stop : Address} {s : CPU} {i j : Nat} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .b delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base j s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    exact jumpTo base i j s pc delta dest

theorem stepCBZ {base stop : Address} {s : CPU} {i j : Nat}
    {r : BitVec 5} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = cbz r delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base (if reg s r = 0#64 then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, cbz, observe, idle, pc]
  · rw [op, cbz]
    have effect : (program base).evalInst (.cbz .W64 false (g r) delta) s =
        (if reg s r = 0#64 then s.setPC (s.pc + delta) else s.advancePC) := by
      simp [Program.evalInst, execInstWithSvc, State.readReg]
    rw [effect]
    by_cases branch : reg s r = 0#64
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepReturn {base stop : Address} {s : CPU} {i : Nat}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .ret .lr)
    (ready : Ready base stop s) (pc : s.pc = site base i) (link : s.readReg64 .lr = stop) :
    Walk base stop [idle base i] s (s.setPC stop) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    change s.setPC (s.readReg64 .lr) = _
    rw [link]

def readWidth (base : Address) (i : Nat) (a : Address) (n : Nat) : Access :=
  ⟨site base i, 4, some (a, n), none⟩

theorem stepByte {base stop : Address} {s : CPU} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = byteLoad d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (readable : s.mem.canRead (reg s r + off) 1 = true) :
    Walk base stop [readWidth base i (reg s r + off) 1] s
      (put base (i + 1) s d ((s.mem.read8 (reg s r + off)).setWidth 64)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, byteLoad, readWidth, evalAddrMode, pc]
  · rw [op]
    change (program base).evalInst (byteLoad d r off) s = _
    have effect : (program base).evalInst (byteLoad d r off) s =
        (s.writeReg64 (g d) ((s.mem.read8 (reg s r + off)).setWidth 64)).advancePC := by
      simp [byteLoad, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg,
        BitVec.zeroExtend]
    rw [effect]
    exact advance base i _ pc

theorem stepAddImm {base stop : Address} {s : CPU} {i : Nat} {d r : BitVec 5} {n : BitVec 12}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = addImm d r n)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s r + n.zeroExtend 64)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, addImm, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (addImm d r n) s =
        (s.writeReg64 (g d) (reg s r + n.zeroExtend 64)).advancePC := by
      simp [addImm, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
        State.readReg, State.writeReg, addResult]
    rw [effect]
    exact advance base i _ pc

theorem subResult (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~b + a) = (1#64 + ~~~b) + a := (BitVec.add_assoc _ _ _).symm
    _ = a + (1#64 + ~~~b) := BitVec.add_comm _ _
    _ = a + (~~~b + 1#64) := congrArg (fun w => a + w) (BitVec.add_comm _ _)

theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  unfold compareFlags
  have eq : (AddWithCarry64 a (~~~b) true).1 = a - b := subResult a b
  change decide ((AddWithCarry64 a (~~~b) true).1 = 0) = _
  have h : a - b = 0#64 ↔ a = b := by bv_omega
  simp [eq, h]

theorem subOne (a : Word) : (AddWithCarry64 a 18446744073709551614 true).1 = a - 1 :=
  subResult a 1

def sub (flags : Bool) (d a b : BitVec 5) : Instr :=
  .addSubShift .W64 (if flags then .SUBS else .SUB) (g d) (g a) (g b) .LSL 0

def subsImm (d r : BitVec 5) (n : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS (g d) (g r) n false

def statusResult (base : Word) (i : Nat) (s : CPU) (d : BitVec 5) (a b : Word) : CPU :=
  flags base i (s.writeReg64 (g d) (a - b)) (compareFlags a b)

theorem stepSub {base stop : Address} {s : CPU} {i : Nat} {d a b : BitVec 5} {set : Bool}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = sub set d a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (if set then statusResult base (i+1) s d (reg s a) (reg s b)
       else put base (i+1) s d (reg s a - reg s b)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, sub, idle, pc]
  · rw [op]
    cases set <;>
      simp [sub, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal,
        shift64, State.readReg, State.writeReg, subResult, compareFlags, statusResult,
        put, flags] <;> exact advance base i _ pc

theorem stepSubsImm {base stop : Address} {s : CPU} {i : Nat} {d r : BitVec 5} {n : BitVec 12}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = subsImm d r n)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (statusResult base (i+1) s d (reg s r) (n.zeroExtend 64)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, subsImm, idle, pc]
  · rw [op]
    simp [subsImm, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.writeReg, subResult, compareFlags, statusResult, flags]
    exact advance base i _ pc

theorem Ready.statusResult {base stop : Address} {s : CPU} (h : Ready base stop s)
    (i : Nat) (d : BitVec 5) (a b : Word) : Ready base stop (statusResult base i s d a b) :=
  ⟨h.loaded, h.live, h.apart⟩

def storedByte (base : Address) (i : Nat) (s : CPU) (r : Address) (v : Byte) : CPU :=
  advanceTo base i (s.setMem (s.mem.write8 r v))

def writeWidth (base : Address) (i : Nat) (a : Address) (n : Nat) : Access :=
  ⟨site base i, 4, none, some (a,n)⟩

theorem stepStoreByte {base stop : Address} {s : CPU} {i : Nat} {r d : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .str .B8 (g d) (.Offset (g r) 0))
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (permitted : s.mem.canWrite (reg s r) 1 = true) :
    Walk base stop [writeWidth base i (reg s r) 1] s
      (storedByte base (i+1) s (reg s r) ((reg s d).setWidth 8)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, writeWidth, evalAddrMode, pc]
  · rw [op]
    simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, permitted, storedByte]
    exact advance base i _ pc

def move (d : BitVec 5) (r : Reg) : Instr :=
  .logicalShift .W64 .ORR (g d) .xzr r .LSL 0

theorem stepMove {base stop : Address} {s : CPU} {i : Nat} {d : BitVec 5} {r : Reg}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = move d r)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (s.readReg64 r)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, move, idle, pc]
  · rw [op]
    simp [move, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
      shift64, State.readReg, State.readReg64, State.writeReg, put]
    exact advance base i _ pc

theorem stepShift62 {base stop : Address} {s : CPU} {i : Nat} {d r : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .bitfield .W64 .UBFM (g d) (g r) 62 63)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s r >>> 62)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, put]
    exact advance base i _ pc

def maskFlags (v : Word) : PState :=
  let bits := v &&& 7
  ⟨bits.msb, bits == 0, false, false⟩

theorem stepTest {base stop : Address} {s : CPU} {i : Nat} {r : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .logicalImm .W64 .ANDS .xzr (g r) 7)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (flags base (i+1) s (maskFlags (reg s r))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg,
      State.writeReg, State.writeReg64, flags, maskFlags]
    exact advance base i _ pc

theorem stepCBNZ {base stop : Address} {s : CPU} {i j : Nat} {r : BitVec 5} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .cbz .W64 true (g r) delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base (if reg s r ≠ 0 then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observe, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (.cbz .W64 true (g r) delta) s =
        (if reg s r ≠ 0 then s.setPC (s.pc + delta) else s.advancePC) := by
      simp [Program.evalInst, execInstWithSvc, State.readReg]
    rw [effect]
    by_cases branch : reg s r = 0#64
    · simpa [branch] using advance base i s pc
    · simpa [branch] using jumpTo base i j s pc delta dest

end Quic.StreamRead.ARM64
