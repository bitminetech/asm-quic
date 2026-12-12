import Proofs.QuicCryptoUnackedARM64Fetch
import Proofs.QuicCryptoUnackedWords

namespace Quic.CryptoUnacked.ARM64

open Arm64 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def advanceTo (base : Address) (i : Nat) (s : Machine) : Machine := s.setPC (site base i)

theorem advance (base : Address) (i : Nat) (s : Machine) (pc : s.pc = site base i) :
    s.advancePC = advanceTo base (i + 1) s := by
  simp [advanceTo, State.advancePC, State.setPC, site, address, pc, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem jumpTo (base : Address) (i j : Nat) (s : Machine) (pc : s.pc = site base i)
    (off : Word) (dest : BitVec.ofNat 64 (4*i) + off = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + off) = advanceTo base j s := by
  simp only [advanceTo, pc, site, address, BitVec.add_assoc, dest]

def armRead (s : Machine) (base : BitVec 5) (off : Word) : Word :=
  s.mem.read64 (reg s base + off)

theorem loadEffect (p : Program) (s : Machine) (dst src : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s src + off) 8 = true) :
    p.evalInst (load dst src off) s =
      (s.writeReg64 (g dst) (armRead s src off)).advancePC := by
  simp [load, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, armRead]

theorem storeEffect (p : Program) (s : Machine) (src dst : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (reg s dst + off) 8 = true) :
    p.evalInst (store src dst off) s =
      (s.setMem (s.mem.write64 (reg s dst + off) (reg s src))).advancePC := by
  simp [store, Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem addEffect (p : Program) (s : Machine) (d a b : BitVec 5) :
    p.evalInst (add d a b) s =
      (s.writeReg64 (g d) (reg s a + reg s b)).advancePC := by
  simp [add, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult]

theorem immediateEffect (p : Program) (s : Machine) (d : BitVec 5) (v : BitVec 16) :
    p.evalInst (immediate d v) s = (s.writeReg64 (g d) (v.zeroExtend 64)).advancePC := by
  simp [immediate, Program.evalInst, execInstWithSvc, State.writeReg]

theorem maddEffect (p : Program) (s : Machine) (d a b c : BitVec 5) :
    p.evalInst (.dataProc3 .W64 .MADD (g d) (g a) (g b) (g c)) s =
      (s.writeReg64 (g d) (reg s c + reg s a * reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem cmpEffect (p : Program) (s : Machine) (a b : BitVec 5) :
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
def writeAt (base : Address) (i : Nat) (a : Address) : Access := ⟨site base i, 4, none, some (a,8)⟩

theorem readReg_writeOther {s : Machine} {d q : BitVec 5} {v : Word} (different : q ≠ d) :
    reg (s.writeReg64 (g d) v) q = reg s q := by
  by_cases hd : d = 31#5 <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different, hd]

theorem readReg_writeSame {s : Machine} {d : BitVec 5} {v : Word} (valid : d ≠ 31#5) :
    reg (s.writeReg64 (g d) v) d = v := by
  simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, valid]

theorem stepLoad {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = load d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (readable : s.mem.canRead (reg s r + off) 8 = true) :
    Walk base stop [readAt base i (reg s r + off)] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (armRead s r off))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · rw [op]
    simp [observation, load, readAt, evalAddrMode, pc]
  · rw [op, loadEffect _ _ _ _ _ readable]
    exact advance base i _ pc

theorem stepAdd {base stop : Address} {s : Machine} {i : Nat} {d a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = add d a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (reg s a + reg s b))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, add, idle, pc]
  · rw [op, addEffect]
    exact advance base i _ pc

theorem stepImm {base stop : Address} {s : Machine} {i : Nat} {d : BitVec 5} {v : BitVec 16}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = immediate d v)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (i + 1) (s.writeReg64 (g d) (v.zeroExtend 64))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, immediate, idle, pc]
  · rw [op, immediateEffect]
    exact advance base i _ pc


@[simp] theorem reg_setPC (s : Machine) (pc : Address) (n : BitVec 5) :
    reg (s.setPC pc) n = reg s n := rfl

@[simp] theorem reg_advanceTo (s : Machine) (base : Address) (i : Nat) (n : BitVec 5) :
    reg (advanceTo base i s) n = reg s n := rfl

def put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) : Machine :=
  advanceTo base i (s.writeReg64 (g r) value)

@[simp] theorem reg_put {s : Machine} {base : Address} {i : Nat} {r : BitVec 5}
    {value : Word} (ok : r ≠ 31#5) : reg (put base i s r value) r = value :=
  readReg_writeSame ok

@[simp] theorem reg_put_other {s : Machine} {base : Address} {i : Nat} {r q : BitVec 5}
    {value : Word} (h : q ≠ r) : reg (put base i s r value) q = reg s q :=
  readReg_writeOther h

@[simp] theorem mem_put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) :
    (put base i s r value).mem = s.mem := rfl

@[simp] theorem pc_put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (value : Word) :
    (put base i s r value).pc = site base i := rfl

theorem Ready.put {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) (r : BitVec 5) (v : Word) : Ready base stop (put base i s r v) :=
  ⟨h.loaded, h.live, h.apart⟩

theorem Ready.advanceTo {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) : Ready base stop (advanceTo base i s) :=
  ⟨h.loaded, h.live, h.apart⟩

def flags (base : Address) (i : Nat) (s : Machine) (p : PState) : Machine :=
  advanceTo base i (s.setPState p)

theorem Ready.flags {base stop : Address} {s : Machine} (h : Ready base stop s)
    (i : Nat) (p : PState) : Ready base stop (flags base i s p) :=
  ⟨h.loaded, h.live, h.apart⟩

@[simp] theorem reg_flags (base : Address) (i : Nat) (s : Machine) (p : PState) (r : BitVec 5) :
    reg (flags base i s p) r = reg s r := rfl

theorem stepCmp {base stop : Address} {s : Machine} {i : Nat} {a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = cmp a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (flags base (i+1) s (compareFlags (reg s a) (reg s b))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, cmp, idle, pc]
  · rw [op, cmpEffect]
    exact advance base i _ pc

theorem stepMadd {base stop : Address} {s : Machine} {i : Nat} {d a b c : BitVec 5}
    (hi : i < words.length)
    (op : instructions[i]'(by exact hi) = .dataProc3 .W64 .MADD (g d) (g a) (g b) (g c))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s c + reg s a * reg s b)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op, maddEffect]
    exact advance base i _ pc

theorem stepCond {base stop : Address} {s : Machine} {i j : Nat} {cc : CondCode} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .bCond cc delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (advanceTo base (if ConditionHolds cc s.pstate then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc + delta) else s.advancePC) = _
    by_cases branch : ConditionHolds cc s.pstate
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepBranch {base stop : Address} {s : Machine} {i j : Nat} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .b delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base j s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    exact jumpTo base i j s pc delta dest

theorem stepCBZ {base stop : Address} {s : Machine} {i j : Nat}
    {r : BitVec 5} {delta : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = cbz r delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (advanceTo base (if reg s r = 0 then j else i+1) s) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, cbz, observation, idle, pc]
  · rw [op, cbz]
    have effect : (program base).evalInst (.cbz .W64 false (g r) delta) s =
        (if reg s r = 0 then s.setPC (s.pc + delta) else s.advancePC) := by
      simp [Program.evalInst, execInstWithSvc, State.readReg]
    rw [effect]
    by_cases branch : reg s r = 0
    · simpa only [branch, if_true] using jumpTo base i j s pc delta dest
    · simpa only [branch, if_false] using advance base i s pc

theorem stepReturn {base stop : Address} {s : Machine} {i : Nat}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .ret .lr)
    (ready : Ready base stop s) (pc : s.pc = site base i) (link : s.readReg64 .lr = stop) :
    Walk base stop [idle base i] s (s.setPC stop) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, idle, pc]
  · rw [op]
    change s.setPC (s.readReg64 .lr) = _
    rw [link]

def readWidth (base : Address) (i : Nat) (a : Address) (n : Nat) : Access :=
  ⟨site base i, 4, some (a, n), none⟩

theorem armRead_codec (s : Machine) (r : BitVec 5) (off : Word) :
    armRead s r off = CryptoUnacked.readWord s.mem.read8 (reg s r + off) := by
  rw [CryptoUnacked.readWord_concat]
  simp [armRead, Memory.read64, address]

theorem stepPair {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 0)
    (first : s.mem.canRead (reg s 1) 8 = true)
    (second : s.mem.canRead (reg s 1 + 8) 8 = true) :
    Walk base stop [readWidth base 0 (reg s 1) 16] s
      (put base 1 (s.writeReg64 (g 3) (s.mem.read64 (reg s 1))) 4
        (s.mem.read64 (reg s 1 + 8))) := by
  apply atStep (i := ⟨0, by decide⟩) ready pc
  · simp [instructions, inputs, observation, readWidth, evalAddrMode, pc]
  · change (program base).evalInst inputs s = _
    change s.mem.canRead (s.readReg64 (g 1)) 8 = true at first
    change s.mem.canRead (s.readReg64 (g 1) + 8) 8 = true at second
    have effect : (program base).evalInst inputs s =
        ((s.writeReg64 (g 3) (s.mem.read64 (reg s 1))).writeReg64 (g 4)
          (s.mem.read64 (reg s 1 + 8))).advancePC := by
      simp [inputs, Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg]
      rintro (left | right)
      · exact False.elim (Bool.noConfusion (first.symm.trans left))
      · exact False.elim (Bool.noConfusion (second.symm.trans right))
    rw [effect]
    exact advance base 0 _ pc

theorem stepByte {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = byteLoad d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (readable : s.mem.canRead (reg s r + off) 1 = true) :
    Walk base stop [readWidth base i (reg s r + off) 1] s
      (put base (i + 1) s d ((s.mem.read8 (reg s r + off)).setWidth 64)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, byteLoad, readWidth, evalAddrMode, pc]
  · rw [op]
    change (program base).evalInst (byteLoad d r off) s = _
    have effect : (program base).evalInst (byteLoad d r off) s =
        (s.writeReg64 (g d) ((s.mem.read8 (reg s r + off)).setWidth 64)).advancePC := by
      simp [byteLoad, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg,
        BitVec.zeroExtend]
    rw [effect]
    exact advance base i _ pc

theorem stepScaled {base stop : Address} {s : Machine} {i : Nat} {d a b : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = addScaled d a b)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s a + (reg s b <<< (7 : Nat)))) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, addScaled, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (addScaled d a b) s =
        (s.writeReg64 (g d) (reg s a + (reg s b <<< (7 : Nat)))).advancePC := by
      simp [addScaled, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal,
        shift64, State.readReg, State.writeReg, addResult]
    rw [effect]
    exact advance base i _ pc

theorem stepAddImm {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5} {n : BitVec 12}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = addImm d r n)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s r + n.zeroExtend 64)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, addImm, idle, pc]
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

theorem stepSubImm {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = subImm d r)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s (put base (i+1) s d (reg s r - 1)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, subImm, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (subImm d r) s =
        (s.writeReg64 (g d) (reg s r - 1)).advancePC := by
      simp [subImm, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
        State.readReg, State.writeReg]
      rw [show (AddWithCarry64 (reg s r) 18446744073709551614#64 true).1 = reg s r - 1#64 from subOne _]
    rw [effect]
    exact advance base i _ pc

theorem stepSubtract {base stop : Address} {s : Machine} {i : Nat} {d : BitVec 5}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = compareSubtract d)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (flags base (i+1) (s.writeReg64 (g d) (reg s d - 1)) (compareFlags (reg s d) 1)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, compareSubtract, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (compareSubtract d) s =
        ((s.writeReg64 (g d) (reg s d - 1)).setPState (compareFlags (reg s d) 1)).advancePC := by
      simp [compareSubtract, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
        State.readReg, State.writeReg, compareFlags]
      rw [show (AddWithCarry64 (reg s d) 18446744073709551614#64 true).1 = reg s d - 1#64 from subOne _]
    rw [effect]
    exact advance base i _ pc

def kindFlags (x : Word) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(1#32)) true).2

theorem kindZero (x : BitVec 8) : (kindFlags (x.setWidth 64)).z = decide (x = 1) := by
  unfold kindFlags
  have width : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by bv_omega
  rw [width]
  change decide ((AddWithCarry32 (x.setWidth 32) (~~~(1#32)) true).1 = 0) = _
  simp [AddWithCarry32, BitVec.setWidth_add]
  congr 1
  bv_omega

theorem stepKind {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 22) :
    Walk base stop [idle base 22] s (flags base 23 s (kindFlags (reg s 12))) := by
  apply atStep (i := ⟨22,by decide⟩) ready pc
  · simp [instructions, compareKind, observation, idle, pc]
  · change (program base).evalInst compareKind s = _
    have effect : (program base).evalInst compareKind s =
        (s.setPState (kindFlags (reg s 12))).advancePC := by
      simp [compareKind, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
        State.readReg, State.writeReg, State.writeReg64, kindFlags, State.readReg32]
    rw [effect]
    exact advance base 22 _ pc

theorem stepMask {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 25) :
    Walk base stop [idle base 25] s (put base 26 s 12 (reg s 12 &&& 0xffffffffffff)) := by
  apply atStep (i := ⟨25, by decide⟩) ready pc
  · simp [instructions, observation, idle, pc]
  · change (program base).evalInst (.logicalImm .W64 .AND (g 12) (g 12) 0xffffffffffff) s = _
    have effect : (program base).evalInst (.logicalImm .W64 .AND (g 12) (g 12) 0xffffffffffff) s =
        (s.writeReg64 (g 12) (reg s 12 &&& 0xffffffffffff)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical,
        State.readReg, State.writeReg]
    rw [effect]
    exact advance base 25 _ pc

theorem stepSelect {base stop : Address} {s : Machine} {i : Nat} {d a b : BitVec 5} {cc : CondCode}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = compareSelect d a b cc)
    (ready : Ready base stop s) (pc : s.pc = site base i) :
    Walk base stop [idle base i] s
      (put base (i+1) s d (if ConditionHolds cc s.pstate then reg s a else reg s b)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, compareSelect, idle, pc]
  · rw [op]
    have effect : (program base).evalInst (compareSelect d a b cc) s =
        (s.writeReg64 (g d) (if ConditionHolds cc s.pstate then reg s a else reg s b)).advancePC := by
      simp [compareSelect, Program.evalInst, execInstWithSvc, execCondSelect, State.readReg,
        State.writeReg]
    rw [effect]
    exact advance base i _ pc

theorem stepTBZ {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 14) :
    Walk base stop [idle base 14] s
      (advanceTo base (if (reg s 10).getLsbD 0 then 15 else 31) s) := by
  apply atStep (i := ⟨14, by decide⟩) ready pc
  · simp [instructions, observation, idle, pc]
  · change (program base).evalInst (.tbz .W32 false (g 10) 0 68) s = _
    have effect : (program base).evalInst (.tbz .W32 false (g 10) 0 68) s =
        (if (reg s 10).getLsbD 0 then s.advancePC else s.setPC (s.pc + 68)) := by
      simp only [Program.evalInst, execInstWithSvc]
      change (if (reg s 10).getLsbD 0 == false then s.setPC (s.pc + 68) else s.advancePC) = _
      cases bit : (reg s 10).getLsbD 0 <;> simp
    rw [effect]
    cases bit : (reg s 10).getLsbD 0
    · simpa only [bit, Bool.false_eq_true, if_false] using jumpTo base 14 31 s pc 68 rfl
    · simpa only [bit, if_true] using advance base 14 s pc

end Quic.CryptoUnacked.ARM64
