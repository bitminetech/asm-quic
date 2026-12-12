import Proofs.QuicAssignIDsARM64Fetch

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline

def advanceTo (base : Address) (i : Nat) (s : Machine) : Machine := s.setPC (site base i)

theorem advance (base : Address) (i : Nat) (s : Machine) (pc : s.pc = site base i) :
    s.advancePC = advanceTo base (i + 1) s := by
  simp [advanceTo, State.advancePC, State.setPC, site, address, pc, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem jumpTo (base : Address) (i j : Nat) (s : Machine) (pc : s.pc = site base i)
    (off : Word) (dest : BitVec.ofNat 64 (4*i) + off = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + off) = advanceTo base j s := by
  simp only [advanceTo, pc, site, address, BitVec.add_assoc, dest]

def readWord (s : Machine) (base : BitVec 5) (off : Word) : Word :=
  s.mem.read64 (reg s base + off)

theorem loadEffect (p : Program) (s : Machine) (dst src : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s src + off) 8 = true) :
    p.evalInst (load dst src off) s =
      (s.writeReg64 (g dst) (readWord s src off)).advancePC := by
  simp [load, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, readWord]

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

theorem minusOneEffect (p : Program) (s : Machine) (r : BitVec 5) :
    p.evalInst (minusOne r) s =
      (s.setPState (AddWithCarry64 (reg s r) 1 false).2).advancePC := by
  simp [minusOne, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.writeReg64]

theorem minusOneZero (a : Word) : (AddWithCarry64 a 1 false).2.z = decide (a = noID) := by
  change ((AddWithCarry64 a 1 false).1 == 0) = _
  rw [addResult]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, noID]
  bv_omega

theorem orEffect (p : Program) (s : Machine) (d a b : BitVec 5) (n : Nat) :
    p.evalInst (.logicalShift .W64 .ORR (g d) (g a) (g b) .LSL n) s =
      (s.writeReg64 (g d) (reg s a ||| (reg s b <<< (n % 64)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg]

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
      (advanceTo base (i + 1) (s.writeReg64 (g d) (readWord s r off))) := by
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

end Quic.AssignIDs.ARM64
