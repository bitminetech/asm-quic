import Proofs.QuicLowSX86_64Memory
import Proofs.QuicLowSX86_64Walk

set_option maxHeartbeats 6000000
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)

def along (p : Public) (s : Cpu) (rows : List Nat) : Cpu := rows.foldl (scalar p.entry) s

theorem alongAppend (p : Public) (s : Cpu) (xs ys : List Nat) :
    along p s (xs ++ ys) = along p (along p s xs) ys := by
  simp only [along, List.foldl_append]

theorem Plan.append {p : Public} {xs ys : List Nat} {s t u : Cpu}
    (first : Plan p xs s t) (second : Plan p ys t u) : Plan p (xs ++ ys) s u := by
  induction xs generalizing s with
  | nil =>
    change s = t at first
    simpa [first] using second
  | cons i xs ih =>
    obtain ⟨valid, pc, ptr, rsp, tail⟩ := first
    exact ⟨valid, pc, ptr, rsp, ih tail⟩

private theorem addressZero (p : Address) : address p 0 = p := by simp [address]

@[simp] private theorem leSize : encodings.length = 52 := by decide

@[simp] private theorem regPC (p : Address) (i : Nat) (s : Cpu) (r : GPR) :
    reg (atPC p i s) r = reg s r := rfl
@[simp] private theorem regPut (s : Cpu) (r d : GPR) (v : Address) :
    reg (write s d v) r = if r = d then v else reg s r := by
  cases r <;> cases d <;> rfl
@[simp] private theorem regLogic (s : Cpu) (sz : Size) (a : Address) (r : GPR) :
    reg (logical s sz a) r = reg s r := rfl
@[simp] private theorem regCmp (s : Cpu) (a b : Address) (r : GPR) :
    reg (cmp s a b) r = reg s r := rfl
@[simp] private theorem regSetFlags (s : Cpu) (f : Flags) (r : GPR) :
    reg (setFlags s f) r = reg s r := rfl
@[simp] private theorem regStore (s : Cpu) (i : Nat) (r d : GPR) :
    reg (store s i r) d = reg s d := rfl
@[simp] private theorem rax (s : Cpu) : s.regs.rax = reg s .rax := rfl
@[simp] private theorem rdi (s : Cpu) : s.regs.rdi = reg s .rdi := rfl
@[simp] private theorem rsp (s : Cpu) : s.regs.rsp = reg s .rsp := rfl
@[simp] private theorem pcRIP (p : Address) (i : Nat) (s : Cpu) :
    (atPC p i s).rip = address p i := rfl
@[simp] private theorem pcFlags (p : Address) (i : Nat) (s : Cpu) :
    (atPC p i s).flags = s.flags := rfl
@[simp] private theorem writeFlags (s : Cpu) (r : GPR) (v : Address) :
    (write s r v).flags = s.flags := rfl
@[simp] private theorem pcMem (p : Address) (i : Nat) (s : Cpu) :
    (atPC p i s).mem = s.mem := rfl
@[simp] private theorem writeMem (s : Cpu) (r : GPR) (v : Address) :
    (write s r v).mem = s.mem := rfl
@[simp] private theorem logicMem (s : Cpu) (a : Address) (sz : Size) :
    (logical s sz a).mem = s.mem := rfl
@[simp] private theorem cmpMem (s : Cpu) (a b : Address) :
    (cmp s a b).mem = s.mem := rfl
@[simp] private theorem setFlagsMem (s : Cpu) (f : Flags) :
    (setFlags s f).mem = s.mem := rfl
@[simp] private theorem getSetFlags (s : Cpu) (f : Flags) :
    (setFlags s f).flags = f := rfl
@[simp] private theorem writeStore (s : Cpu) (i : Nat) (r : GPR) :
    (store s i r).mem = s.mem.writeSize .q (address (reg s .rdi) i) (reg s r) := rfl

def sourceLimbs (s : Cpu) : Limbs := ⟨reg s .rax, reg s .rcx, reg s .rdx, reg s .rsi⟩

def targetLimbs (s : Cpu) : Limbs := ⟨reg s .r11, reg s .r10, reg s .r9, reg s .r8⟩

def readRows : List Nat := List.range 13

theorem readPlan (p : Public) (s : Cpu) (pc : s.rip = p.entry)
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack) :
    let v := readLimbs s.mem p.buffer
    let t := along p s readRows
    Plan p readRows s t ∧ t.rip = address p.entry (if v.zero then 192 else 45) ∧
      sourceLimbs t = v ∧ reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  have rows : readRows = [0,1,2,3,4,5,6,7,8,9,10,11,12] := by decide
  simp [rows, along, scalar, Plan, offsets, pc, ptr, stack, branch, sourceLimbs,
    readLimbs, Limbs.zero, addressZero]

def compareRows (v : Limbs) : List Nat :=
  [13,14,15] ++
  if half.a < v.a then []
  else [16] ++
    if v.a < half.a then []
    else [17,18] ++
      if v.b < half.b then []
      else [19,20,21] ++
        if half.c < v.c then []
        else [22] ++ if v.c < half.c then [] else [23,24,25]

theorem comparePlan (p : Public) (s : Cpu) (pc : s.rip = address p.entry 45)
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack) :
    let v := sourceLimbs s
    let t := along p s (compareRows v)
    Plan p (compareRows v) s t ∧ t.rip = address p.entry (if v.le half then 189 else 100) ∧
      sourceLimbs t = v ∧ reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  have bmax : ¬ 0xffffffffffffffff#64 < reg s .rcx := by
    rw [BitVec.lt_def]
    change ¬18446744073709551615 < (reg s .rcx).toNat
    have bound := (reg s .rcx).isLt
    omega
  by_cases ha : 0x7fffffffffffffff#64 < reg s .rax
  · have hn : ¬reg s .rax < 0x7fffffffffffffff#64 := by
      simp only [BitVec.lt_def] at *
      omega
    simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
      Limbs.le, half, branch, ha, hn]
  · by_cases hn : reg s .rax < 0x7fffffffffffffff#64
    · simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
        Limbs.le, half, branch, ha, hn]
    · by_cases hb : reg s .rcx < 0xffffffffffffffff#64
      · simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
          Limbs.le, half, branch, ha, hn, hb, bmax]
      · by_cases hc : 0x5d576e7357a4501d#64 < reg s .rdx
        · have hn' : ¬reg s .rdx < 0x5d576e7357a4501d#64 := by
            simp only [BitVec.lt_def] at *
            omega
          simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
            Limbs.le, half, branch, ha, hn, hb, bmax, hc, hn']
        · by_cases hn' : reg s .rdx < 0x5d576e7357a4501d#64
          · simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
              Limbs.le, half, branch, ha, hn, hb, bmax, hc, hn']
          · cases hd : (reg s .rsi).ule 0xdfe92f46681b20a0#64 <;>
              simp [compareRows, along, scalar, Plan, offsets, pc, ptr, stack, sourceLimbs,
                Limbs.le, half, branch, ha, hn, hb, bmax, hc, hn', hd]

def subtractionSetup : List Nat := [26,27,28,29]
def subtractionCore : List Nat := [30,31,32,33,34]
def subtractionTail (b : Bool) : List Nat := if b then [] else [35,36,37,38,39]
def subtractionRows (b : Bool) : List Nat :=
  (subtractionSetup ++ subtractionCore) ++ subtractionTail b

private theorem subtractionSetupPlan (p : Public) (s : Cpu) (pc : s.rip = address p.entry 100)
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack) :
    let t := along p s subtractionSetup
    Plan p subtractionSetup s t ∧ t.rip = address p.entry 134 ∧
      sourceLimbs t = sourceLimbs s ∧ targetLimbs t = order ∧
      reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  simp [subtractionSetup, Plan, along, scalar, offsets, pc, ptr, stack,
    sourceLimbs, targetLimbs, order]

private theorem subtractionCorePlan (p : Public) (s : Cpu) (modulus : Limbs)
    (pc : s.rip = address p.entry 134) (ptr : reg s .rdi = p.buffer)
    (stack : reg s .rsp = p.stack)
    (values : targetLimbs s = modulus) :
    let result := modulus.subtract (sourceLimbs s)
    let t := along p s subtractionCore
    Plan p subtractionCore s t ∧ t.rip = address p.entry (if result.1 then 192 else 148) ∧
      targetLimbs t = result.2 ∧ reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  have a : reg s .r11 = modulus.a := congrArg Limbs.a values
  have b : reg s .r10 = modulus.b := congrArg Limbs.b values
  have c : reg s .r9 = modulus.c := congrArg Limbs.c values
  have d : reg s .r8 = modulus.d := congrArg Limbs.d values
  have carry (s : Cpu) (a b : Address) : (cmp s a b).flags.cf = borrow a b false := by simp [cmp]
  simp [subtractionCore, Plan, along, scalar, offsets, pc, ptr, stack, carry,
    sourceLimbs, targetLimbs, Limbs.subtract, branch, Cc.eval, a, b, c, d]
  try rfl

private theorem subtractionTailPlan (p : Public) (s : Cpu) (b : Bool)
    (pc : s.rip = address p.entry (if b then 192 else 148)) (ptr : reg s .rdi = p.buffer)
    (stack : reg s .rsp = p.stack) :
    let t := along p s (subtractionTail b)
    Plan p (subtractionTail b) s t ∧
      t.rip = address p.entry (if b || (targetLimbs s).zero then 192 else 162) ∧
      targetLimbs t = targetLimbs s ∧ reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  cases b <;>
    simp [subtractionTail, Plan, along, scalar, offsets, pc, ptr, stack,
      targetLimbs, Limbs.zero, branch]

theorem subtractionPlan (p : Public) (s : Cpu) (pc : s.rip = address p.entry 100)
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack) :
    let result := order.subtract (sourceLimbs s)
    let rows := subtractionRows result.1
    let t := along p s rows
    Plan p rows s t ∧ t.rip = address p.entry (if result.1 || result.2.zero then 192 else 162) ∧
      targetLimbs t = result.2 ∧ reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧ t.mem = s.mem := by
  let result := order.subtract (sourceLimbs s)
  obtain ⟨setup, pc', limbs, modulus, ptr', stack', mem⟩ := subtractionSetupPlan p s pc ptr stack
  obtain ⟨core, pc'', limbs', ptr'', stack'', mem'⟩ :=
    subtractionCorePlan p _ order pc' ptr' stack' modulus
  rw [limbs] at pc'' limbs'
  obtain ⟨tail, target, limbs'', ptr''', stack''', mem''⟩ :=
    subtractionTailPlan p _ result.1 pc'' ptr'' stack''
  rw [limbs'] at target limbs''
  simp only [subtractionRows, alongAppend]
  refine ⟨?_, target, limbs'', ptr''', stack''', mem''.trans (mem'.trans mem)⟩
  apply Plan.append (xs := subtractionSetup ++ subtractionCore) (ys := subtractionTail result.1) _ tail
  exact Plan.append (xs := subtractionSetup) (ys := subtractionCore) setup core

def finishRows (valid : Bool) : List Nat := if valid then [48,49] else [50,51]

theorem finishPlan (p : Public) (s : Cpu) (valid : Bool)
    (pc : s.rip = address p.entry (if valid then 189 else 192))
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack)
    (ret : s.mem.readSize .q p.stack = p.returnPC) :
    let t := along p s (finishRows valid)
    Plan p (finishRows valid) s t ∧ t.rip = p.returnPC ∧
      t.regs.rax = (if valid then 0 else 2) ∧ t.regs.rsp = p.stack + 8 ∧ t.mem = s.mem := by
  have rr (s : Cpu) : (returned s).rip = s.mem.readSize .q (reg s .rsp) := rfl
  have rs (s : Cpu) : reg (returned s) .rsp = reg s .rsp + 8 := rfl
  have ra (s : Cpu) : reg (returned s) .rax = reg s .rax := rfl
  have rm (s : Cpu) : (returned s).mem = s.mem := rfl
  cases valid <;>
    simp [finishRows, Plan, along, scalar, offsets, pc, ptr, stack, ret, rr, rs, ra, rm]

def commitRows : List Nat := [40,41,42,43,44,45,46,47]

theorem commitPlan (p : Public) (s : Cpu) (pc : s.rip = address p.entry 162)
    (ptr : reg s .rdi = p.buffer) (stack : reg s .rsp = p.stack) :
    let t := along p s commitRows
    Plan p commitRows s t ∧ t.rip = address p.entry 189 ∧
      reg t .rdi = p.buffer ∧ reg t .rsp = p.stack ∧
      t.mem = commitMemory s.mem p.buffer (targetLimbs s) := by
  simp [commitRows, along, scalar, Plan, offsets, pc, ptr, stack,
    commitMemory, targetLimbs, addressZero]

end Quic.LowS.X86_64
