import Proofs.QuicStreamCreditARM64
import Proofs.QuicStreamCreditBaseline

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline
abbrev Machine := Arm64.State

set_option linter.unusedSimpArgs false

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem subResult (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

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

theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
  rw [subResult]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem compareHI (a b : Word) : ConditionHolds .HI (compareFlags a b) = decide (b < a) := by
  simp only [ConditionHolds, compareCarry, compareZero]
  by_cases eq : a = b
  · simp [eq]
  · have compat : b ≤ a ↔ b < a := by
      simp only [BitVec.le_def, BitVec.lt_def]
      have hnat : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      omega
    simp [eq, compat]

theorem compareLS (a b : Word) : ConditionHolds .LS (compareFlags a b) = decide (a ≤ b) := by
  change (!(ConditionHolds .HI (compareFlags a b))) = _
  rw [compareHI]
  by_cases h : b < a
  · have h' : ¬ a ≤ b := by simp only [BitVec.lt_def, BitVec.le_def] at *; omega
    simp [h, h']
  · have h' : a ≤ b := by simp only [BitVec.lt_def, BitVec.le_def] at *; omega
    simp [h, h']

theorem sumOneZero (a : Word) : (AddWithCarry64 a 1 false).2.z = decide (a = noFinal) := by
  change ((AddWithCarry64 a 1 false).1 == 0) = _
  rw [addResult]
  have same : a + 1 = 0 ↔ a = noFinal := by
    change a + 1 = 0 ↔ a = -1
    constructor <;> intro h <;> bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa using same

theorem reg_eq {s : Machine} {d q : BitVec 5} {v : Word} (different : q ≠ d) :
    ((s.writeReg64 (.gpr d) v).readReg64 (.gpr q)) = s.readReg64 (.gpr q) := by
  by_cases hd : d = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different, hd]

theorem lsrCompare (p : Program) (s : Machine) (a b : BitVec 5) (n : Nat) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSR n) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr a))
        (s.readReg64 (.gpr b) >>> (n % 64)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compareFlags]

theorem cmp (p : Program) (s : Machine) (a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compareFlags]

theorem add (p : Program) (s : Machine) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) + s.readReg64 (.gpr b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult]

theorem sub (p : Program) (s : Machine) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUB (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) - s.readReg64 (.gpr b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult]

theorem selectLS (p : Program) (s : Machine) (d a b : BitVec 5) :
    p.evalInst (.condSelect .W64 .CSEL (.gpr d) (.gpr a) (.gpr b) .LS) s =
      (s.writeReg64 (.gpr d) (if ConditionHolds .LS s.pstate then s.readReg64 (.gpr a)
        else s.readReg64 (.gpr b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execCondSelect, State.readReg, State.writeReg]


def eval (p : Program) (i : Nat) (s : Machine) : Machine :=
  p.evalInst instructions[i]! s

def readWord (s : Machine) (base : BitVec 5) (off : Word) : Word :=
  s.mem.read64 (s.readReg64 (.gpr base) + off)

theorem loadWord (p : Program) (s : Machine) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (readWord s b off)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, readWord]

theorem storeWord (p : Program) (s : Machine) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    p.evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

theorem advance (base : Address) (i : Nat) (s : Machine) (pc : s.pc = site base i) :
    s.advancePC = s.setPC (site base (i + 1)) := by
  simp [State.advancePC, State.setPC, site, address, pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem movePCTarget (base : Address) (i j : Nat) (s : Machine) (pc : s.pc = site base i)
    (off : Word) (dest : BitVec.ofNat 64 (4*i) + off = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + off) = s.setPC (site base j) := by
  simp only [pc, site, address, BitVec.add_assoc, dest]

theorem fetch_state {base : Address} {m : Memory} (image : HasImage base m)
    (i : Nat) (inCode : i < words.length) :
    (program base).fetchMem m (site base i) = some instructions[i]! := by
  rw [fetch_at image ⟨i, inCode⟩]
  have instFits : i < instructions.length := inCode
  simp [instFits] <;> rfl

inductive Walk (base stop : Address) : List Access → Machine → Machine → Prop where
  | nil (s : Machine) : Walk base stop [] s s
  | cons {s t u : Machine} {i : Nat} {es : List Access}
      (inCode : i < words.length) (pc : s.pc = site base i)
      (loaded : HasImage base s.mem) (live : s.status = .Running) (within : s.pc ≠ stop)
      (head : eval (program base) i s = t) (tail : Walk base stop es t u) :
      Walk base stop (observation instructions[i]! s :: es) s u

theorem Walk.append {base stop : Address} {s t u : Machine} {es fs : List Access}
    (first : Walk base stop es s t) (rest : Walk base stop fs t u) :
    Walk base stop (es ++ fs) s u := by
  induction first with
  | nil => exact rest
  | cons inc pc img live within head _ ih =>
    exact .cons inc pc img live within head (ih rest)

theorem Walk.execute {base stop : Address} {s t : Machine} {es : List Access}
    (walk : Walk base stop es s t) (ret : t.pc = stop) : Executes base stop es s t := by
  induction walk with
  | nil => exact .done _ ret
  | cons inc pc img live within head _ ih =>
    rw [← head] at ih
    exact .step live within (pc ▸ fetch_state img _ inc) (ih ret)

end Quic.StreamCredit.ARM64
