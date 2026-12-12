import Proofs.QuicLowSARM64Walk
import Proofs.QuicLowSARM64Arithmetic
import Proofs.QuicLowSBytes

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.ARM64

open Arm64
open Quic.Baseline (Address)

def readLimbs (m : Memory) (p : Address) : Limbs :=
  ⟨rev64 (m.read64 p), rev64 (m.read64 (p + 8#64)),
   rev64 (m.read64 (p + 16#64)), rev64 (m.read64 (p + 24#64))⟩

def registerLimbs (s : State) : Limbs :=
  ⟨r64 s .x2, r64 s .x3, r64 s .x4, r64 s .x5⟩

def readPrefix : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private theorem addressZero (p : Address) : address p 0 = p := by simp [address]

@[simp] private theorem pcPC (s : State) (p : Address) : (s.setPC p).pc = p := rfl
@[simp] private theorem pcMem (s : State) (p : Address) : (s.setPC p).mem = s.mem := rfl
@[simp] private theorem pcReg (s : State) (p : Address) (r : BitVec 5) :
    (s.setPC p).regs.regs r = s.regs.regs r := rfl
@[simp] private theorem pcFlags (s : State) (p : Address) :
    (s.setPC p).pstate = s.pstate := rfl
@[simp] private theorem flagsMem (s : State) (f : PState) :
    (s.setPState f).mem = s.mem := rfl
@[simp] private theorem flagsReg (s : State) (f : PState) (r : BitVec 5) :
    (s.setPState f).regs.regs r = s.regs.regs r := rfl
@[simp] private theorem flagsValue (s : State) (f : PState) :
    (s.setPState f).pstate = f := rfl
@[simp] private theorem memValue (s : State) (m : Memory) :
    (s.setMem m).mem = m := rfl
@[simp] private theorem memReg (s : State) (m : Memory) (r : BitVec 5) :
    (s.setMem m).regs.regs r = s.regs.regs r := rfl
@[simp] private theorem readRaw (s : State) (r : BitVec 5) :
    r64 s (.gpr r) = if r = 31#5 then 0 else s.regs.regs r := by
  by_cases h : r = 31#5 <;> simp [r64, State.readReg64, RegFile.read, h]
@[simp] private theorem writeRaw (s : State) (r d : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr d) v).regs.regs r =
      if r = d ∧ d ≠ 31#5 then v else s.regs.regs r := by
  by_cases h : d = 31#5 <;> simp [State.writeReg64, RegFile.write, h]
@[simp] private theorem writeMem (s : State) (d : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr d) v).mem = s.mem := by
  by_cases h : d = 31#5 <;> simp [State.writeReg64, h]
@[simp] private theorem codeLength : words.length = 63 := by decide

theorem prefixPlan (p : Public) (s : State) (pc : s.pc = p.entry) (ptr : r64 s .x0 = p.buffer)
    (readable : ∀ i < 4, s.mem.canRead (address p.buffer (8*i)) 8 = true) :
    let w := readLimbs s.mem p.buffer
    let t := along p.entry s readPrefix
    Plan p readPrefix s t ∧ t.pc = site p.entry (if w.zero then 61 else 10) ∧
    registerLimbs t = w ∧ r64 t .x0 = p.buffer ∧ t.mem = s.mem := by
  have p0 : s.pc = site p.entry 0 := by simpa [site, addressZero] using pc
  have r0 : s.mem.canRead p.buffer 8 = true := by simpa [addressZero] using readable 0 (by decide)
  have r8 : s.mem.canRead (p.buffer + 8#64) 8 = true := readable 1 (by decide)
  have r16 : s.mem.canRead (p.buffer + 16#64) 8 = true := readable 2 (by decide)
  have r24 : s.mem.canRead (p.buffer + 24#64) 8 = true := readable 3 (by decide)
  change s.regs.regs 0#5 = p.buffer at ptr
  by_cases h : (readLimbs s.mem p.buffer).zero = true
  all_goals
    simp [readPrefix, Plan, along, List.foldl_cons, List.foldl_nil, scalar, allowed,
      registerLimbs, readLimbs, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr, Limbs.zero, r0, r8, r16, r24, ptr, p0] at h ⊢
  all_goals
    try (split <;> rfl)

def compareSetup : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

def compareBranches (v : Limbs) : List Nat :=
  [23, 24] ++
  (if half.a < v.a then []
   else [25] ++
    (if v.a < half.a then []
     else [26, 27] ++
      (if half.b < v.b then []
       else [28] ++
        (if v.b < half.b then []
         else [29, 30] ++
          (if half.c < v.c then []
           else [31] ++ (if v.c < half.c then [] else [32, 33]))))))

def compareRows (v : Limbs) : List Nat := compareSetup ++ compareBranches v

theorem alongAppend (base : Address) (s : State) (xs ys : List Nat) :
    along base s (xs ++ ys) = along base (along base s xs) ys := by
  simp only [along, List.foldl_append]

private theorem appendPlan {p : Public} {xs ys : List Nat} {s t u : State}
    (first : Plan p xs s t) (second : Plan p ys t u) :
    Plan p (xs ++ ys) s u := by
  induction xs generalizing s with
  | nil =>
    change s = t at first
    simpa [first] using second
  | cons i xs ih =>
    obtain ⟨valid, pc, allowed, ptr, tail⟩ := first
    exact ⟨valid, pc, allowed, ptr, ih tail⟩

private theorem compareSetupPlan (p : Public) (s : State) (pc : s.pc = site p.entry 10) :
    let t := along p.entry s compareSetup
    Plan p compareSetup s t ∧ t.pc = site p.entry 23 ∧ registerLimbs t = registerLimbs s ∧
      r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem ∧
      t.regs.regs 6#5 = 0x7fffffffffffffff#64 ∧ t.regs.regs 7#5 = 0xffffffffffffffff#64 ∧
      t.regs.regs 8#5 = 0x5d576e7357a4501d#64 ∧ t.regs.regs 9#5 = 0xdfe92f46681b20a0#64 := by
  simp [compareSetup, Plan, along, scalar, allowed, registerLimbs, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
    pc]

private theorem compareBranchesPlan (p : Public) (s : State) (pc : s.pc = site p.entry 23)
    (a : s.regs.regs 6#5 = 0x7fffffffffffffff#64) (b : s.regs.regs 7#5 = 0xffffffffffffffff#64)
    (c : s.regs.regs 8#5 = 0x5d576e7357a4501d#64) (d : s.regs.regs 9#5 = 0xdfe92f46681b20a0#64) :
    let v := registerLimbs s
    let t := along p.entry s (compareBranches v)
    Plan p (compareBranches v) s t ∧
    t.pc = site p.entry (if v.le half then 59 else 34) ∧
    registerLimbs t = v ∧ r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem := by
  have bmax : ¬ 0xffffffffffffffff#64 < s.regs.regs 3#5 := by
    rw [BitVec.lt_def]
    change ¬ 18446744073709551615 < (s.regs.regs 3#5).toNat
    have bound := (s.regs.regs 3#5).isLt
    omega
  by_cases ha : 0x7fffffffffffffff#64 < s.regs.regs 2#5
  · have hna : ¬ s.regs.regs 2#5 < 0x7fffffffffffffff#64 := by
      simp only [BitVec.lt_def] at *
      omega
    simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
      pc, a, b, c, d, ha, hna]
  · by_cases hna : s.regs.regs 2#5 < 0x7fffffffffffffff#64
    · simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
        pc, a, b, c, d, ha, hna]
    · by_cases hb : s.regs.regs 3#5 < 0xffffffffffffffff#64
      · simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
          pc, a, b, c, d, ha, hna, hb, bmax]
      · by_cases hc : 0x5d576e7357a4501d#64 < s.regs.regs 4#5
        · have hnc : ¬ s.regs.regs 4#5 < 0x5d576e7357a4501d#64 := by
            simp only [BitVec.lt_def] at *
            omega
          simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
            pc, a, b, c, d, ha, hna, hb, bmax, hc, hnc]
        · by_cases hnc : s.regs.regs 4#5 < 0x5d576e7357a4501d#64
          · simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
              pc, a, b, c, d, ha, hna, hb, bmax, hc, hnc]
          · cases hd : (s.regs.regs 5#5).ule 0xdfe92f46681b20a0#64 <;>
              simp [compareBranches, Plan, along, scalar, allowed, registerLimbs, Limbs.le, half, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
                pc, a, b, c, d, ha, hna, hb, bmax, hc, hnc, hd]

theorem comparePlan (p : Public) (s : State) (pc : s.pc = site p.entry 10) :
    let v := registerLimbs s
    let t := along p.entry s (compareRows v)
    Plan p (compareRows v) s t ∧
    t.pc = site p.entry (if v.le half then 59 else 34) ∧
    registerLimbs t = v ∧ r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem := by
  obtain ⟨setup, pc', limbs, ptr, mem, a, b, c, d⟩ := compareSetupPlan p s pc
  obtain ⟨branches, pc'', limbs', ptr', mem'⟩ := compareBranchesPlan p _ pc' a b c d
  rw [limbs] at branches pc'' limbs' ptr' mem'
  simp only [compareRows, alongAppend]
  refine ⟨?_, pc'', limbs', ptr'.trans ptr, mem'.trans mem⟩
  exact appendPlan (xs := compareSetup) (ys := compareBranches (registerLimbs s)) setup branches

def subtractionSetup : List Nat := [34, 35, 36, 37, 38, 39, 40, 41, 42, 43]

def subtractionCore : List Nat := [44, 45, 46, 47, 48]

def subtractionTail (borrowed : Bool) : List Nat := if borrowed then [] else [49, 50, 51, 52]

def subtractionRows (borrowed : Bool) : List Nat :=
  (subtractionSetup ++ subtractionCore) ++ subtractionTail borrowed

private theorem subResult0 (a b : Word) :
    (AddWithCarry64 a (~~~b) true).1 = diff a b false := subResult a b false

private theorem subCarry0 (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = !(borrow a b false) := subCarry a b false

private theorem subtractionSetupPlan (p : Public) (s : State) (pc : s.pc = site p.entry 34) :
    let t := along p.entry s subtractionSetup
    Plan p subtractionSetup s t ∧ t.pc = site p.entry 44 ∧ registerLimbs t = registerLimbs s ∧
      r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem ∧
      t.regs.regs 6#5 = order.a ∧ t.regs.regs 7#5 = order.b ∧
      t.regs.regs 8#5 = order.c ∧ t.regs.regs 9#5 = order.d := by
  simp [subtractionSetup, Plan, along, scalar, allowed, registerLimbs, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr, order,
    pc]

private theorem subtractionCorePlan (p : Public) (s : State) (modulus : Limbs) (pc : s.pc = site p.entry 44)
    (a : s.regs.regs 6#5 = modulus.a) (b : s.regs.regs 7#5 = modulus.b)
    (c : s.regs.regs 8#5 = modulus.c) (d : s.regs.regs 9#5 = modulus.d) :
    let result := modulus.subtract (registerLimbs s)
    let t := along p.entry s subtractionCore
    Plan p subtractionCore s t ∧ t.pc = site p.entry (if result.1 then 61 else 49) ∧
    registerLimbs t = result.2 ∧ r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem := by
  simp [subtractionCore, Plan, along, scalar, allowed, registerLimbs, Limbs.subtract,
    Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr, pc, ConditionHolds, subResult, subCarry, subResult0, subCarry0,
    a, b, c, d]
  split <;> rfl

private theorem subtractionTailPlan (p : Public) (s : State) (b : Bool)
    (pc : s.pc = site p.entry (if b then 61 else 49)) :
    let t := along p.entry s (subtractionTail b)
    Plan p (subtractionTail b) s t ∧
    t.pc = site p.entry (if b || (registerLimbs s).zero then 61 else 53) ∧
    registerLimbs t = registerLimbs s ∧ r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem := by
  cases b <;>
    simp [subtractionTail, Plan, along, scalar, allowed, registerLimbs, Limbs.zero,
      Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr, pc]
  split <;> rfl

theorem subtractionPlan (p : Public) (s : State) (pc : s.pc = site p.entry 34) :
    let result := order.subtract (registerLimbs s)
    let rows := subtractionRows result.1
    let t := along p.entry s rows
    Plan p rows s t ∧ t.pc = site p.entry (if result.1 || result.2.zero then 61 else 53) ∧
    registerLimbs t = result.2 ∧ r64 t .x0 = r64 s .x0 ∧ t.mem = s.mem := by
  let result := order.subtract (registerLimbs s)
  obtain ⟨setup, pc', limbs, ptr, mem, a, b, c, d⟩ := subtractionSetupPlan p s pc
  obtain ⟨core, pc'', limbs', ptr', mem'⟩ := subtractionCorePlan p _ order pc' a b c d
  rw [limbs] at pc'' limbs'
  obtain ⟨tail, target, limbs'', ptr'', mem''⟩ := subtractionTailPlan p _ result.1 pc''
  rw [limbs'] at target limbs''
  simp only [subtractionRows, alongAppend]
  refine ⟨?_, target, limbs'', ptr''.trans (ptr'.trans ptr), mem''.trans (mem'.trans mem)⟩
  apply appendPlan (xs := subtractionSetup ++ subtractionCore) (ys := subtractionTail result.1) _ tail
  exact appendPlan (xs := subtractionSetup) (ys := subtractionCore) setup core

def finishRows (valid : Bool) : List Nat := if valid then [59, 60] else [61, 62]

theorem finishPlan (p : Public) (s : State) (valid : Bool)
    (pc : s.pc = site p.entry (if valid then 59 else 61))
    (ret : r64 s .lr = p.returnPC) :
    let t := along p.entry s (finishRows valid)
    Plan p (finishRows valid) s t ∧ t.pc = p.returnPC ∧
    r64 t .x0 = (if valid then 0 else 2) ∧ t.mem = s.mem := by
  change s.regs.regs 30#5 = p.returnPC at ret
  cases valid <;>
    simp [finishRows, Plan, along, scalar, allowed, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr, pc, ret]

def commitRows : List Nat := [53, 54, 55, 56, 57, 58]

def commitMemory (m : Memory) (p : Address) (v : Limbs) : Memory :=
  (((m.write64 p (rev64 v.a)).write64 (p + 8#64) (rev64 v.b)).write64
      (p + 16#64) (rev64 v.c)).write64 (p + 24#64) (rev64 v.d)

@[simp] theorem writeKeepsGrant (m : Memory) (p q : Address) (v : Word) (w : Nat) :
    (m.write64 p v).canWrite q w = m.canWrite q w := by
  induction w generalizing q with
  | zero => rfl
  | succ w ih =>
    let grant := fun (x : Option Perm) => x.w && !x.x
    change (grant ((m.write64 p v).perm q) && (m.write64 p v).canWrite (q + 1#64) w) =
      (grant (m.perm q) && m.canWrite (q + 1#64) w)
    rw [ih, permWrite]

theorem commitPlan (p : Public) (s : State)
    (pc : s.pc = site p.entry 53) (ptr : r64 s .x0 = p.buffer)
    (writable : ∀ i < 4, s.mem.canWrite (address p.buffer (8*i)) 8 = true) :
    let t := along p.entry s commitRows
    Plan p commitRows s t ∧ t.pc = site p.entry 59 ∧
    t.mem = commitMemory s.mem p.buffer (registerLimbs s) := by
  have w0 : s.mem.canWrite p.buffer 8 = true := by simpa [addressZero] using writable 0 (by decide)
  have w8 : s.mem.canWrite (p.buffer + 8#64) 8 = true := writable 1 (by decide)
  have w16 : s.mem.canWrite (p.buffer + 16#64) 8 = true := writable 2 (by decide)
  have w24 : s.mem.canWrite (p.buffer + 24#64) 8 = true := writable 3 (by decide)
  change s.regs.regs 0#5 = p.buffer at ptr
  simp [commitRows, Plan, along, scalar, allowed, registerLimbs, commitMemory, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.lr,
    pc, ptr, w0, w8, w16, w24]

end Quic.LowS.ARM64
