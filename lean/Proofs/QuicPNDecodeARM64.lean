import Requirements.QuicPNDecodeARM64
import Proofs.QuicPNDecodeReference

namespace Quic.PNDecode.ARM64

open Arm64

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2000
set_option maxHeartbeats 8000000

private def instruction (i : Fin words.length) : Instr :=
  (Arm64.decode words[i.val]).getD (.ret (.gpr 30))

private theorem decoded (i : Fin words.length) :
    Arm64.decode words[i.val] = some (instruction i) := by decide +revert +kernel

private def addr (base : Word64) (offset : Nat) := base + BitVec.ofNat 64 offset

private theorem fetchInstruction {base : Word64} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (addr base (4 * i.val)) = some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  simp only [addr, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
  rfl

private theorem replayOne (base : Word64) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base (4 * i.val))
    (ev : observe s (instruction i) = event)
    (exec : (program base).evalInst (instruction i) s = t) :
    Fetched (program base) s [event] t := by
  subst event
  subst t
  exact .next running (pc ▸ fetchInstruction loaded i) (.done _)

private theorem fetchedJoin {prog : Program} {s t u : State} {a b : List Event}
    (h : Fetched prog s a t) (h' : Fetched prog t b u) : Fetched prog s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private def put (base : Word64) (offset : Nat) (s : State) (r : BitVec 5) (v : Word64) : State :=
  (s.writeReg64 (.gpr r) v).setPC (addr base offset)

private def jump (base : Word64) (offset : Nat) (s : State) : State :=
  s.setPC (addr base offset)

private def flags (base : Word64) (offset : Nat) (s : State) (p : PState) : State :=
  (s.setPState p).setPC (addr base offset)

private def readAt (base : Word64) (off : Nat) (a : Word64) : Event :=
  (addr base off, some (a, 8), none)

private def atSite (base : Word64) (off : Nat) : Event :=
  (addr base off, none, none)

private theorem wordLoad (base : Word64) (s : State) (d b : BitVec 5)
    (allowed : s.mem.canRead (ptr s b) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) 0)) s =
      (s.writeReg64 (.gpr d) (wordAt s b)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr b)) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, ptr, wordAt]

private theorem advanceAt (base : Word64) (s : State) (off : Nat)
    (pc : s.pc = addr base off) : s.advancePC = jump base (off + 4) s := by
  simp only [State.advancePC, jump, State.setPC, pc, addr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem jumpBy (base : Word64) (s : State) (off to : Nat) (delta : Word64)
    (pc : s.pc = addr base off)
    (displacement : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 to) :
    s.setPC (s.pc + delta) = jump base to s := by
  simp only [jump, pc, addr, BitVec.add_assoc, displacement]

private theorem subResult (x y : Word64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private def widthMask (s : State) : Word64 := (wordAt s 1 - 8) &&& ~~~24

private def widthFlags (s : State) : PState :=
  { n := (widthMask s).msb, z := widthMask s == 0, c := false, v := false }

private def afterWidth (base : Word64) (s : State) : State :=
  let t1 := put base 4 s 1 (wordAt s 1)
  let t2 := put base 8 t1 4 (wordAt s 1 - 8)
  let t3 := flags base 12 t2 (widthFlags s)
  jump base (if widthMask s = 0 then 16 else 156) t3

private theorem replayWidth (base : Word64) (s : State) (e : Entry base s) :
    Fetched (program base) s
      [readAt base 0 (ptr s 1), atSite base 4, atSite base 8, atSite base 12] (afterWidth base s) := by
  let t1 := put base 4 s 1 (wordAt s 1)
  let t2 := put base 8 t1 4 (wordAt s 1 - 8)
  let t3 := flags base 12 t2 (widthFlags s)
  have h1 : Fetched (program base) s [readAt base 0 (ptr s 1)] t1 := by
    apply replayOne base s t1 ⟨0, by decide⟩ e.image e.running
    · simpa [addr] using e.pc
    · change (s.pc, some (ptr s 1 + 0, 8), none) = _
      simp [readAt, addr, e.pc]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
      rw [wordLoad base s 1 1 e.bitsReadable]
      simp [t1, put, State.advancePC, State.setPC, State.writeReg64, e.pc, addr]
  have h2 : Fetched (program base) t1 [atSite base 4] t2 := by
    apply replayOne base t1 t2 ⟨1, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 1) 8 false) t1 = _
      have sub := subResult (wordAt s 1#5) 8#64
      change (AddWithCarry64 (wordAt s 1#5) 18446744073709551607#64 true).1 = wordAt s 1#5 - 8#64 at sub
      simp [Program.evalInst, execInstWithSvc, evalAddSub, sub, t2, t1, put, State.advancePC,
        State.setPC, State.writeReg, State.readReg, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, addr, BitVec.add_assoc]
  have h3 : Fetched (program base) t2 [atSite base 8] t3 := by
    apply replayOne base t2 t3 ⟨2, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 4) 0xffffffffffffffe7) t2 = _
      simp [Program.evalInst, execInstWithSvc, evalLogical, t3, t2, flags, put, State.advancePC,
        State.setPC, State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPState,
        RegFile.read, RegFile.write, addr, BitVec.add_assoc, widthFlags, widthMask]
  have h4 : Fetched (program base) t3 [atSite base 12] (afterWidth base s) := by
    apply replayOne base t3 (afterWidth base s) ⟨3, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.bCond .NE 144) t3 = _
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds]
      change (if !(widthMask s == 0) then t3.setPC (t3.pc + 144) else t3.advancePC) = _
      by_cases h : widthMask s = 0
      · have b : (widthMask s == 0) = true := beq_iff_eq.mpr h
        simp only [afterWidth, h, if_true]
        exact advanceAt base t3 12 rfl
      · have b : (widthMask s == 0) = false := beq_eq_false_iff_ne.mpr h
        simp only [b, Bool.not_false, if_true, afterWidth, h, if_false]
        exact jumpBy base t3 12 156 144 rfl (by decide)
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 h4))

/-- The exact ARM64 path that rejects a malformed width returns without a store. -/
theorem rejectsInvalidWidth (base : Word64) (s : State) (e : Entry base s)
    (bad : (wordAt s 1 - 8) &&& ~~~24 ≠ 0) :
    ∃ t, Fetched (program base) s (invalidWidthTrace base s) t ∧
      t.mem = s.mem ∧ NormalReturn s t := by
  have h : widthMask s ≠ 0 := bad
  let pre := afterWidth base s
  let marked := put base 160 pre 0 2
  let t := marked.setPC (ptr s 30)
  have pc : pre.pc = addr base 156 := by
    change addr base (if widthMask s = 0 then 16 else 156) = addr base 156
    rw [if_neg h]
  have h5 : Fetched (program base) pre [atSite base 156] marked := by
    apply replayOne base pre marked ⟨39, by decide⟩ e.image e.running pc
    · change (pre.pc, none, none) = _
      rw [pc]
      rfl
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) pre = _
      change (pre.writeReg64 (.gpr 0) 2).advancePC = _
      exact advanceAt base (pre.writeReg64 (.gpr 0) 2) 156 pc
  have h6 : Fetched (program base) marked [atSite base 160] t := by
    apply replayOne base marked t ⟨40, by decide⟩ e.image e.running rfl
    · rfl
    · change marked.setPC (ptr marked 30) = t
      rfl
  have hfull := fetchedJoin (replayWidth base s e) (fetchedJoin h5 h6)
  have href : reference s = .invalidArgument := by
    rw [reference, ← wordDecode_correct, wordDecode, if_pos bad]
  refine ⟨t, ?_, rfl, ?_⟩
  · simpa [invalidWidthTrace, readAt, atSite, addr] using hfull
  · refine ⟨rfl, rfl, e.running, ?_, ?_, ?_⟩
    · rw [href]
      rfl
    · intro r hr
      have n0 : r ≠ 0#5 := by intro eq; subst r; contradiction
      have n1 : r ≠ 1#5 := by intro eq; subst r; contradiction
      have n4 : r ≠ 4#5 := by intro eq; subst r; contradiction
      simp [t, marked, pre, afterWidth, put, jump, flags, State.setPC, State.setPState,
        State.writeReg64, RegFile.read, RegFile.write, n0, n1, n4]
    · rfl

private def compareFlags (a b : Word64) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem compareCarry (a b : Word64) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem compareZero (a b : Word64) : (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]

private theorem compareInstruction (base : Word64) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (ptr s a) (ptr s b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPState, ptr]

private theorem branchHI (base : Word64) (s : State) (a b displacement : Word64)
    (flag : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .HI displacement) s =
      if b < a then s.setPC (s.pc + displacement) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flag, compareCarry, compareZero, BitVec.lt_def]
  by_cases h : b.toNat < a.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · by_cases eq : a.toNat = b.toNat
    · simp [eq]
    · have lt : a.toNat < b.toNat := by omega
      simp [h, eq, Nat.not_le_of_gt lt]

private theorem addResult (x y : Word64) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem addImmOne (base : Word64) (s : State) (r : BitVec 5) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr r) (.gpr r) 1 false) s =
      (s.writeReg64 (.gpr r) (ptr s r + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, addResult, ptr]

private theorem movImm (base : Word64) (s : State) (r : BitVec 5) (v : BitVec 16) (sh : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr r) v sh) s =
      (s.writeReg64 (.gpr r) (v.zeroExtend 64 <<< sh)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

private def expectedWord (s : State) : Word64 := wordAt s 2 + 1
private def limit : Word64 := 1#64 <<< (62 : Nat)

private def afterLargest (base : Word64) (s : State) : State :=
  let t4 := afterWidth base s
  let t5 := put base 20 t4 2 (wordAt s 2)
  let t6 := put base 24 t5 2 (expectedWord s)
  let t7 := put base 28 t6 9 limit
  let t8 := flags base 32 t7 (compareFlags (expectedWord s) limit)
  jump base (if limit < expectedWord s then 156 else 36) t8

private theorem replayLargest (base : Word64) (s : State) (e : Entry base s)
    (good : widthMask s = 0) :
    Fetched (program base) (afterWidth base s)
      [readAt base 16 (ptr s 2), atSite base 20, atSite base 24, atSite base 28, atSite base 32]
      (afterLargest base s) := by
  let t4 := afterWidth base s
  let t5 := put base 20 t4 2 (wordAt s 2)
  let t6 := put base 24 t5 2 (expectedWord s)
  let t7 := put base 28 t6 9 limit
  let t8 := flags base 32 t7 (compareFlags (expectedWord s) limit)
  have pc4 : t4.pc = addr base 16 := by
    change addr base (if widthMask s = 0 then 16 else 156) = _
    rw [if_pos good]
  have h5 : Fetched (program base) t4 [readAt base 16 (ptr s 2)] t5 := by
    apply replayOne base t4 t5 ⟨4, by decide⟩ e.image e.running pc4
    · change (t4.pc, some (ptr s 2 + 0#64, 8), none) = _
      simp only [pc4, BitVec.add_zero, readAt]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) t4 = _
      rw [wordLoad base t4 2 2 (by exact e.largestReadable)]
      exact advanceAt base (t4.writeReg64 (.gpr 2) (wordAt t4 2)) 16 pc4
  have h6 : Fetched (program base) t5 [atSite base 20] t6 := by
    apply replayOne base t5 t6 ⟨5, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 1 false) t5 = _
      rw [addImmOne]
      exact advanceAt base (t5.writeReg64 (.gpr 2) (expectedWord s)) 20 rfl
  have h7 : Fetched (program base) t6 [atSite base 24] t7 := by
    apply replayOne base t6 t7 ⟨6, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0x4000 48) t6 = _
      rw [movImm]
      exact advanceAt base (t6.writeReg64 (.gpr 9) limit) 24 rfl
  have h8 : Fetched (program base) t7 [atSite base 28] t8 := by
    apply replayOne base t7 t8 ⟨7, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 9) .LSL 0) t7 = _
      rw [compareInstruction]
      exact advanceAt base (t7.setPState (compareFlags (expectedWord s) limit)) 28 rfl
  have h9 : Fetched (program base) t8 [atSite base 32] (afterLargest base s) := by
    apply replayOne base t8 (afterLargest base s) ⟨8, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.bCond .HI 124) t8 = _
      rw [branchHI base t8 (expectedWord s) limit 124 rfl]
      unfold afterLargest
      by_cases h : limit < expectedWord s
      · rw [if_pos h, if_pos h]
        exact jumpBy base t8 32 156 124 rfl (by decide)
      · rw [if_neg h, if_neg h]
        exact advanceAt base t8 32 rfl
  exact fetchedJoin h5 (fetchedJoin h6 (fetchedJoin h7 (fetchedJoin h8 h9)))

private theorem branchCS (base : Word64) (s : State) (a b displacement : Word64)
    (flag : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .CS displacement) s =
      if b ≤ a then s.setPC (s.pc + displacement) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flag, compareCarry, BitVec.le_def]

private theorem branchCC (base : Word64) (s : State) (a b displacement : Word64)
    (flag : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .CC displacement) s =
      if a < b then s.setPC (s.pc + displacement) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flag, compareCarry, BitVec.lt_def]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.le_of_not_gt, Nat.not_le_of_gt]

private theorem branchLS (base : Word64) (s : State) (a b displacement : Word64)
    (flag : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .LS displacement) s =
      if a ≤ b then s.setPC (s.pc + displacement) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flag, compareCarry, compareZero, BitVec.le_def]
  by_cases h : b.toNat < a.toNat
  · simp [Nat.le_of_lt h, Nat.ne_of_gt h, Nat.not_le_of_gt h]
  · by_cases e : a.toNat = b.toNat
    · simp [e]
    · have lt : a.toNat < b.toNat := by omega
      simp [e, Nat.not_le_of_gt lt, Nat.le_of_lt lt]

private theorem addShift (base : Word64) (s : State) (d a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (ptr s a + ptr s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult, ptr]

private theorem subShift (base : Word64) (s : State) (d a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUB (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (ptr s a - ptr s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult, ptr]

private theorem shiftL (base : Word64) (s : State) (d a b : BitVec 5)
    (bound : (ptr s b).toNat < 64) :
    (program base).evalInst (.dataProc2 .W64 .LSLV (.gpr d) (.gpr a) (.gpr b)) s =
      (s.writeReg64 (.gpr d) (ptr s a <<< (ptr s b).toNat)).advancePC := by
  change (s.readReg64 (.gpr b)).toNat < 64 at bound
  simp [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg,
    ptr, shift64, Nat.mod_eq_of_lt bound]

private theorem shiftR (base : Word64) (s : State) (d a b : BitVec 5)
    (bound : (ptr s b).toNat < 64) :
    (program base).evalInst (.dataProc2 .W64 .LSRV (.gpr d) (.gpr a) (.gpr b)) s =
      (s.writeReg64 (.gpr d) (ptr s a >>> (ptr s b).toNat)).advancePC := by
  change (s.readReg64 (.gpr b)).toNat < 64 at bound
  simp [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg,
    ptr, shift64, Nat.mod_eq_of_lt bound]

private theorem widthBound (s : State) (good : widthMask s = 0) :
    (wordAt s 1).toNat < 64 := by
  have c : wordAt s 1 = 8 ∨ wordAt s 1 = 16 ∨ wordAt s 1 = 24 ∨ wordAt s 1 = 32 := by
    by_cases c : wordAt s 1 = 8 ∨ wordAt s 1 = 16 ∨ wordAt s 1 = 24 ∨ wordAt s 1 = 32
    · exact c
    · simp only [not_or] at c
      exact False.elim ((invalidWidth _).mpr c good)
  rcases c with c | c | c | c <;> rw [c] <;> decide

private def window (s : State) : Word64 := 1#64 <<< (wordAt s 1).toNat

private def afterTruncated (base : Word64) (s : State) : State :=
  let t9 := afterLargest base s
  let t10 := put base 40 t9 4 1
  let t11 := put base 44 t10 4 (window s)
  let t12 := put base 48 t11 0 (wordAt s 0)
  let t13 := flags base 52 t12 (compareFlags (wordAt s 0) (window s))
  jump base (if window s ≤ wordAt s 0 then 148 else 56) t13

private theorem replayTruncated (base : Word64) (s : State) (e : Entry base s)
    (good : widthMask s = 0) (goodLargest : ¬limit < expectedWord s) :
    Fetched (program base) (afterLargest base s)
      [atSite base 36, atSite base 40, readAt base 44 (ptr s 0), atSite base 48, atSite base 52]
      (afterTruncated base s) := by
  let t9 := afterLargest base s
  let t10 := put base 40 t9 4 1
  let t11 := put base 44 t10 4 (window s)
  let t12 := put base 48 t11 0 (wordAt s 0)
  let t13 := flags base 52 t12 (compareFlags (wordAt s 0) (window s))
  have pc9 : t9.pc = addr base 36 := by
    change addr base (if limit < expectedWord s then 156 else 36) = _
    rw [if_neg goodLargest]
  have h10 : Fetched (program base) t9 [atSite base 36] t10 := by
    apply replayOne base t9 t10 ⟨9, by decide⟩ e.image e.running pc9
    · change (t9.pc, none, none) = _
      rw [pc9]
      rfl
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 1 0) t9 = _
      rw [movImm]
      exact advanceAt base (t9.writeReg64 (.gpr 4) 1) 36 pc9
  have h11 : Fetched (program base) t10 [atSite base 40] t11 := by
    apply replayOne base t10 t11 ⟨10, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 1)) t10 = _
      rw [shiftL base t10 4 4 1 (by exact widthBound s good)]
      exact advanceAt base (t10.writeReg64 (.gpr 4) (window s)) 40 rfl
  have h12 : Fetched (program base) t11 [readAt base 44 (ptr s 0)] t12 := by
    apply replayOne base t11 t12 ⟨11, by decide⟩ e.image e.running rfl
    · change (addr base 44, some (ptr s 0 + 0#64, 8), none) = _
      simp only [BitVec.add_zero, readAt]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) t11 = _
      rw [wordLoad base t11 0 0 (by exact e.truncReadable)]
      exact advanceAt base (t11.writeReg64 (.gpr 0) (wordAt s 0)) 44 rfl
  have h13 : Fetched (program base) t12 [atSite base 48] t13 := by
    apply replayOne base t12 t13 ⟨12, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 4) .LSL 0) t12 = _
      rw [compareInstruction]
      exact advanceAt base (t12.setPState (compareFlags (wordAt s 0) (window s))) 48 rfl
  have h14 : Fetched (program base) t13 [atSite base 52] (afterTruncated base s) := by
    apply replayOne base t13 (afterTruncated base s) ⟨13, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.bCond .CS 96) t13 = _
      rw [branchCS base t13 (wordAt s 0) (window s) 96 rfl]
      unfold afterTruncated
      by_cases h : window s ≤ wordAt s 0
      · rw [if_pos h, if_pos h]
        exact jumpBy base t13 52 148 96 rfl (by decide)
      · rw [if_neg h, if_neg h]
        exact advanceAt base t13 52 rfl
  exact fetchedJoin h10 (fetchedJoin h11 (fetchedJoin h12 (fetchedJoin h13 h14)))

private def half (s : State) : Word64 := window s >>> (1 : Nat)
private def shiftedExpected (s : State) : Word64 := expectedWord s >>> (wordAt s 1).toNat
private def candidateWord (s : State) : Word64 :=
  (shiftedExpected s <<< (wordAt s 1).toNat) + wordAt s 0

private def afterCandidate (base : Word64) (s : State) : State :=
  let t15 := put base 60 (afterTruncated base s) 5 (half s)
  let t16 := put base 64 t15 7 (shiftedExpected s)
  let t17 := put base 68 t16 7 (shiftedExpected s <<< (wordAt s 1).toNat)
  let t18 := put base 72 t17 7 (candidateWord s)
  let t19 := put base 76 t18 8 (candidateWord s + half s)
  let t20 := flags base 80 t19 (compareFlags (candidateWord s + half s) (expectedWord s))
  jump base (if expectedWord s < candidateWord s + half s then 104 else 84) t20

private theorem replayCandidate (base : Word64) (s : State) (e : Entry base s)
    (good : widthMask s = 0) (goodTruncated : ¬window s ≤ wordAt s 0) :
    Fetched (program base) (afterTruncated base s)
      ([56, 60, 64, 68, 72, 76, 80].map (atSite base)) (afterCandidate base s) := by
  let t14 := afterTruncated base s
  let t15 := put base 60 t14 5 (half s)
  let t16 := put base 64 t15 7 (shiftedExpected s)
  let t17 := put base 68 t16 7 (shiftedExpected s <<< (wordAt s 1).toNat)
  let t18 := put base 72 t17 7 (candidateWord s)
  let t19 := put base 76 t18 8 (candidateWord s + half s)
  let t20 := flags base 80 t19 (compareFlags (candidateWord s + half s) (expectedWord s))
  have pc14 : t14.pc = addr base 56 := by
    change addr base (if window s ≤ wordAt s 0 then 148 else 56) = _
    rw [if_neg goodTruncated]
  have h15 : Fetched (program base) t14 [atSite base 56] t15 := by
    apply replayOne base t14 t15 ⟨14, by decide⟩ e.image e.running pc14
    · change (t14.pc, none, none) = _
      rw [pc14]
      rfl
    · change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 5) (.gpr 4) 1 63) t14 = _
      have shift (old x : Word64) : evalBitfield .W64 .UBFM old x 1 63 = x >>> (1 : Nat) := by
        have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
        simp [evalBitfield, eq]
      simp only [Program.evalInst, execInstWithSvc, execBitfield, shift]
      exact advanceAt base (t14.writeReg64 (.gpr 5) (half s)) 56 pc14
  have h16 : Fetched (program base) t15 [atSite base 60] t16 := by
    apply replayOne base t15 t16 ⟨15, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 2) (.gpr 1)) t15 = _
      rw [shiftR base t15 7 2 1 (by exact widthBound s good)]
      exact advanceAt base (t15.writeReg64 (.gpr 7) (shiftedExpected s)) 60 rfl
  have h17 : Fetched (program base) t16 [atSite base 64] t17 := by
    apply replayOne base t16 t17 ⟨16, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 1)) t16 = _
      rw [shiftL base t16 7 7 1 (by exact widthBound s good)]
      exact advanceAt base (t16.writeReg64 (.gpr 7) (shiftedExpected s <<< (wordAt s 1).toNat)) 64 rfl
  have h18 : Fetched (program base) t17 [atSite base 68] t18 := by
    apply replayOne base t17 t18 ⟨17, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 0) .LSL 0) t17 = _
      rw [addShift]
      exact advanceAt base (t17.writeReg64 (.gpr 7) (candidateWord s)) 68 rfl
  have h19 : Fetched (program base) t18 [atSite base 72] t19 := by
    apply replayOne base t18 t19 ⟨18, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 8) (.gpr 7) (.gpr 5) .LSL 0) t18 = _
      rw [addShift]
      exact advanceAt base (t18.writeReg64 (.gpr 8) (candidateWord s + half s)) 72 rfl
  have h20 : Fetched (program base) t19 [atSite base 76] t20 := by
    apply replayOne base t19 t20 ⟨19, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) t19 = _
      rw [compareInstruction]
      exact advanceAt base (t19.setPState (compareFlags (candidateWord s + half s) (expectedWord s))) 76 rfl
  have h21 : Fetched (program base) t20 [atSite base 80] (afterCandidate base s) := by
    apply replayOne base t20 (afterCandidate base s) ⟨20, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.bCond .HI 24) t20 = _
      rw [branchHI base t20 (candidateWord s + half s) (expectedWord s) 24 rfl]
      unfold afterCandidate
      by_cases h : expectedWord s < candidateWord s + half s
      · rw [if_pos h, if_pos h]
        exact jumpBy base t20 80 104 24 rfl (by decide)
      · rw [if_neg h, if_neg h]
        exact advanceAt base t20 80 rfl
  exact fetchedJoin h15 (fetchedJoin h16 (fetchedJoin h17 (fetchedJoin h18
    (fetchedJoin h19 (fetchedJoin h20 h21)))))

private def pastHalfBelow (s : State) : Prop := expectedWord s < candidateWord s + half s
private def upperProhibited (s : State) : Prop := limit - window s ≤ candidateWord s

private instance (s : State) : Decidable (pastHalfBelow s) := by unfold pastHalfBelow; infer_instance
private instance (s : State) : Decidable (upperProhibited s) := by unfold upperProhibited; infer_instance

private def afterUpper (base : Word64) (s : State) : State :=
  let t22 := put base 88 (afterCandidate base s) 8 (limit - window s)
  let t23 := flags base 92 t22 (compareFlags (candidateWord s) (limit - window s))
  if upperProhibited s then jump base 104 t23
  else
    let t24 := jump base 96 t23
    let t25 := put base 100 t24 7 (candidateWord s + window s)
    jump base 128 t25

private theorem replayUpper (base : Word64) (s : State) (e : Entry base s)
    (h : ¬ pastHalfBelow s) :
    Fetched (program base) (afterCandidate base s)
      (([84, 88, 92] ++ if upperProhibited s then [] else [96, 100]).map (atSite base))
      (afterUpper base s) := by
  let t21 := afterCandidate base s
  let t22 := put base 88 t21 8 (limit - window s)
  let t23 := flags base 92 t22 (compareFlags (candidateWord s) (limit - window s))
  have pc21 : t21.pc = addr base 84 := by
    change addr base (if pastHalfBelow s then 104 else 84) = _
    rw [if_neg h]
  have h22 : Fetched (program base) t21 [atSite base 84] t22 := by
    apply replayOne base t21 t22 ⟨21, by decide⟩ e.image e.running pc21
    · change (t21.pc, none, none) = _
      rw [pc21]
      rfl
    · change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 8) (.gpr 9) (.gpr 4) .LSL 0) t21 = _
      rw [subShift]
      exact advanceAt base (t21.writeReg64 (.gpr 8) (limit - window s)) 84 pc21
  have h23 : Fetched (program base) t22 [atSite base 88] t23 := by
    apply replayOne base t22 t23 ⟨22, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0) t22 = _
      rw [compareInstruction]
      exact advanceAt base (t22.setPState (compareFlags (candidateWord s) (limit - window s))) 88 rfl
  by_cases prohibited : upperProhibited s
  · have h24 : Fetched (program base) t23 [atSite base 92] (afterUpper base s) := by
      apply replayOne base t23 (afterUpper base s) ⟨23, by decide⟩ e.image e.running rfl
      · rfl
      · change (program base).evalInst (.bCond .CS 12) t23 = _
        rw [branchCS base t23 (candidateWord s) (limit - window s) 12 rfl, if_pos (show limit - window s ≤ candidateWord s from prohibited)]
        unfold afterUpper
        rw [if_pos prohibited]
        exact jumpBy base t23 92 104 12 rfl (by decide)
    simpa only [prohibited, if_true] using fetchedJoin h22 (fetchedJoin h23 h24)
  · let t24 := jump base 96 t23
    let t25 := put base 100 t24 7 (candidateWord s + window s)
    have h24 : Fetched (program base) t23 [atSite base 92] t24 := by
      apply replayOne base t23 t24 ⟨23, by decide⟩ e.image e.running rfl
      · rfl
      · change (program base).evalInst (.bCond .CS 12) t23 = _
        rw [branchCS base t23 (candidateWord s) (limit - window s) 12 rfl, if_neg (show ¬limit - window s ≤ candidateWord s from prohibited)]
        exact advanceAt base t23 92 rfl
    have h25 : Fetched (program base) t24 [atSite base 96] t25 := by
      apply replayOne base t24 t25 ⟨24, by decide⟩ e.image e.running rfl
      · rfl
      · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 4) .LSL 0) t24 = _
        rw [addShift]
        exact advanceAt base (t24.writeReg64 (.gpr 7) (candidateWord s + window s)) 96 rfl
    have h26 : Fetched (program base) t25 [atSite base 100] (afterUpper base s) := by
      apply replayOne base t25 (afterUpper base s) ⟨25, by decide⟩ e.image e.running rfl
      · rfl
      · change t25.setPC (t25.pc + 28) = _
        unfold afterUpper
        rw [if_neg prohibited]
        exact jumpBy base t25 100 128 28 rfl (by decide)
    simpa only [prohibited, if_false] using fetchedJoin h22 (fetchedJoin h23
      (fetchedJoin h24 (fetchedJoin h25 h26)))

private def aboveHalf (s : State) : Prop := expectedWord s + half s < candidateWord s
private def enoughToSubtract (s : State) : Prop := window s ≤ candidateWord s

private instance (s : State) : Decidable (aboveHalf s) := by unfold aboveHalf; infer_instance
private instance (s : State) : Decidable (enoughToSubtract s) := by unfold enoughToSubtract; infer_instance

private def lowerPrefix (base : Word64) (s : State) : State :=
  if pastHalfBelow s then afterCandidate base s else afterUpper base s

private def afterLower (base : Word64) (s t26 : State) : State :=
  let t27 := put base 108 t26 8 (expectedWord s + half s)
  let t28 := flags base 112 t27 (compareFlags (candidateWord s) (expectedWord s + half s))
  if aboveHalf s then
    let t29 := jump base 116 t28
    let t30 := flags base 120 t29 (compareFlags (candidateWord s) (window s))
    if enoughToSubtract s then
      let t31 := jump base 124 t30
      put base 128 t31 7 (candidateWord s - window s)
    else jump base 128 t30
  else jump base 128 t28

private def lowerSites (s : State) : List Nat :=
  [104, 108, 112] ++ if aboveHalf s then
    [116, 120] ++ if enoughToSubtract s then [124] else [] else []

private theorem replayLower (base : Word64) (s t26 : State)
    (image : HasImage base t26.mem) (running : t26.status = .Running)
    (pc26 : t26.pc = addr base 104) (reg2 : ptr t26 2 = expectedWord s)
    (reg4 : ptr t26 4 = window s) (reg5 : ptr t26 5 = half s)
    (cand : ptr t26 7 = candidateWord s) :
    Fetched (program base) t26 ((lowerSites s).map (atSite base)) (afterLower base s t26) := by
  let t27 := put base 108 t26 8 (expectedWord s + half s)
  let t28 := flags base 112 t27 (compareFlags (candidateWord s) (expectedWord s + half s))
  have h27 : Fetched (program base) t26 [atSite base 104] t27 := by
    apply replayOne base t26 t27 ⟨26, by decide⟩ image running pc26
    · change (t26.pc, none, none) = _
      rw [pc26]
      rfl
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 8) (.gpr 2) (.gpr 5) .LSL 0) t26 = _
      rw [addShift]
      rw [reg2, reg5]
      exact advanceAt base (t26.writeReg64 (.gpr 8) (expectedWord s + half s)) 104 pc26
  have h28 : Fetched (program base) t27 [atSite base 108] t28 := by
    apply replayOne base t27 t28 ⟨27, by decide⟩ image running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0) t27 = _
      rw [compareInstruction]
      change (t27.setPState (compareFlags (ptr t26 7) (expectedWord s + half s))).advancePC = _
      rw [cand]
      exact advanceAt base (t27.setPState (compareFlags (candidateWord s) (expectedWord s + half s))) 108 rfl
  by_cases above : aboveHalf s
  · let t29 := jump base 116 t28
    let t30 := flags base 120 t29 (compareFlags (candidateWord s) (window s))
    have h29 : Fetched (program base) t28 [atSite base 112] t29 := by
      apply replayOne base t28 t29 ⟨28, by decide⟩ image running rfl
      · rfl
      · change (program base).evalInst (.bCond .LS 16) t28 = _
        rw [branchLS base t28 (candidateWord s) (expectedWord s + half s) 16 rfl,
          if_neg (fun hle => Nat.not_le_of_gt (BitVec.lt_def.mp above) (BitVec.le_def.mp hle))]
        exact advanceAt base t28 112 rfl
    have h30 : Fetched (program base) t29 [atSite base 116] t30 := by
      apply replayOne base t29 t30 ⟨29, by decide⟩ image running rfl
      · rfl
      · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0) t29 = _
        rw [compareInstruction]
        change (t29.setPState (compareFlags (ptr t26 7) (ptr t26 4))).advancePC = _
        rw [cand, reg4]
        exact advanceAt base (t29.setPState (compareFlags (candidateWord s) (window s))) 116 rfl
    by_cases enough : enoughToSubtract s
    · let t31 := jump base 124 t30
      have h31 : Fetched (program base) t30 [atSite base 120] t31 := by
        apply replayOne base t30 t31 ⟨30, by decide⟩ image running rfl
        · rfl
        · change (program base).evalInst (.bCond .CC 8) t30 = _
          rw [branchCC base t30 (candidateWord s) (window s) 8 rfl,
            if_neg (by exact fun hlt => Nat.not_le_of_gt (BitVec.lt_def.mp hlt) (BitVec.le_def.mp enough))]
          exact advanceAt base t30 120 rfl
      have h32 : Fetched (program base) t31 [atSite base 124] (afterLower base s t26) := by
        apply replayOne base t31 (afterLower base s t26) ⟨31, by decide⟩ image running rfl
        · rfl
        · change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 7) (.gpr 7) (.gpr 4) .LSL 0) t31 = _
          rw [subShift]
          change (t31.writeReg64 (.gpr 7) (ptr t26 7 - ptr t26 4)).advancePC = _
          rw [cand, reg4]
          unfold afterLower
          rw [if_pos above, if_pos enough]
          exact advanceAt base (t31.writeReg64 (.gpr 7) (candidateWord s - window s)) 124 rfl
      simpa only [lowerSites, above, enough, if_true] using
        fetchedJoin h27 (fetchedJoin h28 (fetchedJoin h29 (fetchedJoin h30 (fetchedJoin h31 h32))))
    · have h31 : Fetched (program base) t30 [atSite base 120] (afterLower base s t26) := by
        apply replayOne base t30 (afterLower base s t26) ⟨30, by decide⟩ image running rfl
        · rfl
        · change (program base).evalInst (.bCond .CC 8) t30 = _
          rw [branchCC base t30 (candidateWord s) (window s) 8 rfl,
            if_pos (BitVec.lt_def.mpr (Nat.lt_of_not_ge (fun hw => enough (BitVec.le_def.mpr hw))))]
          unfold afterLower
          rw [if_pos above, if_neg enough]
          exact jumpBy base t30 120 128 8 rfl (by decide)
      simpa only [lowerSites, above, enough, if_true, if_false] using
        fetchedJoin h27 (fetchedJoin h28 (fetchedJoin h29 (fetchedJoin h30 h31)))
  · have h29 : Fetched (program base) t28 [atSite base 112] (afterLower base s t26) := by
      apply replayOne base t28 (afterLower base s t26) ⟨28, by decide⟩ image running rfl
      · rfl
      · change (program base).evalInst (.bCond .LS 16) t28 = _
        rw [branchLS base t28 (candidateWord s) (expectedWord s + half s) 16 rfl,
          if_pos (BitVec.le_def.mpr (Nat.le_of_not_gt (fun hlt => above (BitVec.lt_def.mpr hlt))))]
        unfold afterLower
        rw [if_neg above]
        exact jumpBy base t28 112 128 16 rfl (by decide)
    simpa only [lowerSites, above, if_false] using fetchedJoin h27 (fetchedJoin h28 h29)

private theorem stableCell (m : Memory) (p a value : Word64)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem stableAll {m n : Memory} (a : Word64) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

private theorem stableImage (base p : Word64) (m : Memory) (value : Word64) (loaded : HasImage base m)
    (apart : separate base (4 * words.length) p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := addr base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 41 := i.isLt
    exact apart (4 * i.val + j) k (by change _ < 164; omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]



private def preCommit (base : Word64) (s : State) : State :=
  if pastHalfBelow s ∨ upperProhibited s then afterLower base s (lowerPrefix base s) else afterUpper base s

private def resultWord (s : State) : Word64 :=
  if pastHalfBelow s ∨ upperProhibited s then
    if aboveHalf s ∧ enoughToSubtract s then candidateWord s - window s else candidateWord s
  else candidateWord s + window s

private theorem finalValue (s : State) (w : widthMask s = 0)
    (l : ¬ limit < expectedWord s) (r : ¬ window s ≤ wordAt s 0) :
    reference s = if resultWord s < limit then .ok (resultWord s).toNat else .invalidPacket := by
  rw [reference, ← wordDecode_correct]
  unfold wordDecode wordResult
  rw [if_neg (by intro ne; exact ne w)]
  change (if limit < expectedWord s then _ else if window s ≤ wordAt s 0 then _ else _) = _
  rw [if_neg l, if_neg r]
  have sw : ¬ (pastHalfBelow s ∨ upperProhibited s) ↔
      candidateWord s + half s ≤ expectedWord s ∧ candidateWord s < limit - window s := by
    simp only [pastHalfBelow, upperProhibited, not_or, BitVec.lt_def, BitVec.le_def]
    omega
  let v :=
    if candidateWord s + half s ≤ expectedWord s ∧ candidateWord s < limit - window s then
      candidateWord s + window s
    else if aboveHalf s ∧ enoughToSubtract s then candidateWord s - window s else candidateWord s
  change (if v < limit then Result.ok v.toNat else .invalidPacket) =
    if resultWord s < limit then Result.ok (resultWord s).toNat else .invalidPacket
  suffices hv : v = resultWord s by rw [hv]
  unfold v resultWord
  by_cases h : pastHalfBelow s ∨ upperProhibited s
  · rw [if_neg (fun hu => (sw.mpr hu) h), if_pos h]
  · rw [if_pos (sw.mp h), if_neg h]

private def storeAt (base : Word64) (off : Nat) (a : Word64) : Event :=
  (addr base off, none, some (a, 8))

private theorem argumentExit (base : Word64) (t : State) (image : HasImage base t.mem)
    (running : t.status = .Running) (pc : t.pc = addr base 156) :
    Fetched (program base) t ([156, 160].map (atSite base))
      ((put base 160 t 0 2).setPC (ptr t 30)) := by
  let u := put base 160 t 0 2
  have h1 : Fetched (program base) t [atSite base 156] u := by
    apply replayOne base t u ⟨39, by decide⟩ image running pc
    · exact congrArg (fun a => (a, none, none)) pc
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) t = _
      rw [movImm]
      exact advanceAt base (t.writeReg64 (.gpr 0) 2) 156 pc
  have h2 : Fetched (program base) u [atSite base 160] (u.setPC (ptr t 30)) := by
    exact replayOne base u _ ⟨40, by decide⟩ image running rfl rfl rfl
  exact fetchedJoin h1 h2

private theorem packetExit (base : Word64) (t : State) (image : HasImage base t.mem)
    (running : t.status = .Running) (pc : t.pc = addr base 148) :
    Fetched (program base) t ([148, 152].map (atSite base))
      ((put base 152 t 0 3).setPC (ptr t 30)) := by
  let u := put base 152 t 0 3
  have h1 : Fetched (program base) t [atSite base 148] u := by
    apply replayOne base t u ⟨37, by decide⟩ image running pc
    · exact congrArg (fun a => (a, none, none)) pc
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 3 0) t = _
      rw [movImm]
      exact advanceAt base (t.writeReg64 (.gpr 0) 3) 148 pc
  have h2 : Fetched (program base) u [atSite base 152] (u.setPC (ptr t 30)) := by
    exact replayOne base u _ ⟨38, by decide⟩ image running rfl rfl rfl
  exact fetchedJoin h1 h2

private theorem wordStore (base : Word64) (s : State) (d b : BitVec 5)
    (allowed : s.mem.canWrite (ptr s b) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) 0)) s =
      (s.setMem (s.mem.write64 (ptr s b) (ptr s d))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr b)) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed, ptr]

private theorem successExit (base : Word64) (t : State) (image : HasImage base t.mem)
    (running : t.status = .Running) (pc : t.pc = addr base 136)
    (writable : t.mem.canWrite (ptr t 3) 8 = true)
    (apart : separate base (4 * words.length) (ptr t 3) 8) :
    let write := (t.setMem (t.mem.write64 (ptr t 3) (ptr t 7))).setPC (addr base 140)
    let ret := put base 144 write 0 0
    Fetched (program base) t [storeAt base 136 (ptr t 3), atSite base 140, atSite base 144]
      (ret.setPC (ptr t 30)) := by
  dsimp only
  let u := (t.setMem (t.mem.write64 (ptr t 3) (ptr t 7))).setPC (addr base 140)
  let v := put base 144 u 0 0
  have preserved : HasImage base u.mem :=
    stableImage base (ptr t 3) t.mem (ptr t 7) image apart
  have h1 : Fetched (program base) t [storeAt base 136 (ptr t 3)] u := by
    apply replayOne base t u ⟨34, by decide⟩ image running pc
    · change (t.pc, none, some (ptr t 3 + 0#64, 8)) = _
      simp only [pc, BitVec.add_zero, storeAt]
    · change (program base).evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 3) 0)) t = _
      rw [wordStore base t 7 3 writable]
      exact advanceAt base (t.setMem (t.mem.write64 (ptr t 3) (ptr t 7))) 136 pc
  have h2 : Fetched (program base) u [atSite base 140] v := by
    apply replayOne base u v ⟨35, by decide⟩ preserved running rfl
    · rfl
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) u = _
      rw [movImm]
      exact advanceAt base (u.writeReg64 (.gpr 0) 0) 140 rfl
  have h3 : Fetched (program base) v [atSite base 144] (v.setPC (ptr t 30)) :=
    replayOne base v _ ⟨36, by decide⟩ preserved running rfl rfl rfl
  exact fetchedJoin h1 (fetchedJoin h2 h3)

private theorem move_reg (base : Word64) (off : Nat) (s : State) (r q : BitVec 5)
    (v : Word64) (valid : r ≠ 31#5) (different : q ≠ r) :
    (put base off s r v).regs.read q = s.regs.read q := by
  simp [put, State.setPC, State.writeReg64, RegFile.read, RegFile.write, valid, different]

private theorem jump_reg (base : Word64) (off : Nat) (s : State) (r : BitVec 5) :
    (jump base off s).regs.read r = s.regs.read r := rfl

private theorem flags_reg (base : Word64) (off : Nat) (s : State) (p : PState) (r : BitVec 5) :
    (flags base off s p).regs.read r = s.regs.read r := rfl

private def PrefixFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ ambient t = ambient s ∧
    ptr t 3 = ptr s 3 ∧ (∀ r : BitVec 5, 10 ≤ r.toNat → t.regs.read r = s.regs.read r)

private theorem finishArgumentFrame (base : Word64) (s t : State)
    (frame : PrefixFrame s t) (running : s.status = .Running)
    (status : reference s = .invalidArgument) :
    let u := (put base 160 t 0 2).setPC (ptr t 30)
    u.mem = outputMemory s ∧ NormalReturn s u := by
  rcases frame with ⟨mem, amb, _, nv⟩
  have lr : ptr t 30 = ptr s 30 := nv 30 (by decide)
  have hr := congrArg State.status amb
  have hsp := congrArg State.sp amb
  refine ⟨?_, lr, hsp, hr.trans running, ?_, ?_, amb⟩
  · simpa only [outputMemory, status] using mem
  · simp [status, Result.status, ptr, put, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · intro r n
    have ne : r ≠ 0#5 := by intro eq; subst r; contradiction
    simpa [put, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, ne] using nv r n

private theorem finishPacketFrame (base : Word64) (s t : State)
    (frame : PrefixFrame s t) (running : s.status = .Running)
    (status : reference s = .invalidPacket) :
    let u := (put base 152 t 0 3).setPC (ptr t 30)
    u.mem = outputMemory s ∧ NormalReturn s u := by
  rcases frame with ⟨mem, amb, _, nv⟩
  have lr : ptr t 30 = ptr s 30 := nv 30 (by decide)
  have hr := congrArg State.status amb
  have hsp := congrArg State.sp amb
  refine ⟨?_, lr, hsp, hr.trans running, ?_, ?_, amb⟩
  · simpa only [outputMemory, status] using mem
  · simp [status, Result.status, ptr, put, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · intro r n
    have ne : r ≠ 0#5 := by intro eq; subst r; contradiction
    simpa [put, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, ne] using nv r n

private theorem finishSuccessFrame (base : Word64) (s t : State)
    (frame : PrefixFrame s t) (running : s.status = .Running)
    (status : reference s = .ok (ptr t 7).toNat) :
    let write := (t.setMem (t.mem.write64 (ptr t 3) (ptr t 7))).setPC (addr base 140)
    let ret := put base 144 write 0 0
    let u := ret.setPC (ptr t 30)
    u.mem = outputMemory s ∧ NormalReturn s u := by
  rcases frame with ⟨mem, amb, out, nv⟩
  have lr : ptr t 30 = ptr s 30 := nv 30 (by decide)
  have hr := congrArg State.status amb
  have hsp := congrArg State.sp amb
  refine ⟨?_, lr, hsp, hr.trans running, ?_, ?_, amb⟩
  · change t.mem.write64 (ptr t 3) (ptr t 7) = _
    rw [outputMemory, status]
    change _ = s.mem.write64 (ptr s 3) (BitVec.ofNat 64 (ptr t 7).toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, mem, out]
  · simp [status, Result.status, ptr, put, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write]
  · intro r n
    have ne : r ≠ 0#5 := by intro eq; subst r; contradiction
    simpa [put, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, ne] using nv r n

private theorem prepCommit (base : Word64) (s t : State) (image : HasImage base t.mem)
    (running : t.status = .Running) (pc : t.pc = addr base 128)
    (arg7 : ptr t 7 = resultWord s) (arg9 : ptr t 9 = limit) :
    let q := flags base 132 t (compareFlags (resultWord s) limit)
    let u := jump base (if resultWord s < limit then 136 else 148) q
    Fetched (program base) t [atSite base 128, atSite base 132] u := by
  dsimp only
  let q := flags base 132 t (compareFlags (resultWord s) limit)
  let u := jump base (if resultWord s < limit then 136 else 148) q
  have h1 : Fetched (program base) t [atSite base 128] q := by
    apply replayOne base t q ⟨32, by decide⟩ image running pc
    · exact congrArg (fun a => (a, none, none)) pc
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 9) .LSL 0) t = _
      rw [compareInstruction, arg7, arg9]
      exact advanceAt base (t.setPState (compareFlags (resultWord s) limit)) 128 pc
  have h2 : Fetched (program base) q [atSite base 132] u := by
    apply replayOne base q u ⟨33, by decide⟩ image running rfl
    · rfl
    · change (program base).evalInst (.bCond .CS 16) q = _
      rw [branchCS base q (resultWord s) limit 16 rfl]
      by_cases lt : resultWord s < limit
      · have ng : ¬limit ≤ resultWord s := fun h => Nat.not_le_of_gt (BitVec.lt_def.mp lt) (BitVec.le_def.mp h)
        rw [if_neg ng]
        unfold u
        rw [if_pos lt]
        exact advanceAt base q 132 rfl
      · have ge : limit ≤ resultWord s := BitVec.le_def.mpr (Nat.le_of_not_gt fun h => lt (BitVec.lt_def.mpr h))
        rw [if_pos ge]
        unfold u
        rw [if_neg lt]
        exact jumpBy base q 132 148 16 rfl (by decide)
  exact fetchedJoin h1 h2

private def headTrace (base : Word64) (s : State) : List Event :=
  [readAt base 0 (ptr s 1), atSite base 4, atSite base 8, atSite base 12]

private def largestTrace (base : Word64) (s : State) : List Event :=
  [readAt base 16 (ptr s 2), atSite base 20, atSite base 24, atSite base 28, atSite base 32]

private def truncTrace (base : Word64) (s : State) : List Event :=
  [atSite base 36, atSite base 40, readAt base 44 (ptr s 0), atSite base 48, atSite base 52]

private def candidateTrace (base : Word64) (s : State) : List Event :=
  ([56, 60, 64, 68, 72, 76, 80] ++
    (if pastHalfBelow s then [] else
      [84, 88, 92] ++ if upperProhibited s then [] else [96, 100]) ++
    (if pastHalfBelow s ∨ upperProhibited s then lowerSites s else [])).map (atSite base)

private def commitTrace (base : Word64) (s : State) : List Event :=
  [atSite base 128, atSite base 132] ++
    if resultWord s < limit then [storeAt base 136 (ptr s 3), atSite base 140, atSite base 144]
    else [148, 152].map (atSite base)

private def traceOf (base : Word64) (s : State) : List Event :=
  headTrace base s ++
    if widthMask s = 0 then
      largestTrace base s ++
        if limit < expectedWord s then [156, 160].map (atSite base)
        else truncTrace base s ++
          if window s ≤ wordAt s 0 then [148, 152].map (atSite base)
          else candidateTrace base s ++ commitTrace base s
    else [156, 160].map (atSite base)

private theorem preCommitReplay (base : Word64) (s : State) (e : Entry base s)
    (width : widthMask s = 0) (truncated : ¬window s ≤ wordAt s 0) :
    Fetched (program base) (afterTruncated base s) (candidateTrace base s) (preCommit base s) := by
  have c := replayCandidate base s e width truncated
  by_cases h : pastHalfBelow s
  · have ho : pastHalfBelow s ∨ upperProhibited s := Or.inl h
    have pc : (afterCandidate base s).pc = addr base 104 := by
      change addr base (if pastHalfBelow s then 104 else 84) = _
      rw [if_pos h]
    have l := replayLower base s (afterCandidate base s) e.image e.running pc rfl rfl rfl rfl
    simpa only [candidateTrace, preCommit, lowerPrefix, if_pos h, if_pos ho, List.nil_append,
      List.map_append] using fetchedJoin c l
  · have u := replayUpper base s e h
    by_cases p : upperProhibited s
    · have ho : pastHalfBelow s ∨ upperProhibited s := Or.inr p
      let t := afterUpper base s
      have ht : t = jump base 104 (flags base 92 (put base 88 (afterCandidate base s) 8
          (limit - window s)) (compareFlags (candidateWord s) (limit - window s))) := by
        unfold t afterUpper
        rw [if_pos p]
      have l := replayLower base s t (by rw [ht]; exact e.image) (by rw [ht]; exact e.running)
        (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)
      simpa only [candidateTrace, preCommit, lowerPrefix, if_neg h, if_pos p, if_pos ho,
        List.nil_append, List.append_nil, List.map_append, List.append_assoc] using
        fetchedJoin c (fetchedJoin u l)
    · have ho : ¬(pastHalfBelow s ∨ upperProhibited s) := not_or.mpr ⟨h, p⟩
      simpa only [candidateTrace, preCommit, if_neg h, if_neg p, if_neg ho, List.append_nil,
        List.map_append] using fetchedJoin c u

private theorem preCommitState (base : Word64) (s : State) :
    let t := preCommit base s
    t.pc = addr base 128 ∧ ptr t 7 = resultWord s ∧ ptr t 9 = limit ∧ PrefixFrame s t := by
  dsimp only
  have high (r : BitVec 5) (h : 10 ≤ r.toNat) (i : BitVec 5) (hi : i.toNat < 10) : r ≠ i := by
    intro eq
    subst r
    omega
  have frame (t : State) (mem : t.mem = s.mem) (amb : ambient t = ambient s)
      (out : ptr t 3 = ptr s 3) (nv : ∀ r : BitVec 5, 10 ≤ r.toNat → t.regs.read r = s.regs.read r) :
      PrefixFrame s t := ⟨mem, amb, out, nv⟩
  by_cases h : pastHalfBelow s <;> by_cases p : upperProhibited s
  all_goals by_cases b : aboveHalf s <;> by_cases n : enoughToSubtract s
  all_goals
    simp only [preCommit, resultWord, h, p, true_or, false_or, if_true, if_false, b, n,
      false_and, true_and, and_false, lowerPrefix, afterLower, afterUpper]
    refine ⟨rfl, rfl, rfl, frame _ rfl rfl rfl ?_⟩
    intro r hr
    simp only [afterCandidate, afterTruncated, afterLargest, afterWidth, jump_reg, flags_reg]
    repeat first
      | rw [move_reg _ _ _ _ _ _ (by decide) (high r hr _ (by decide))]
      | rw [jump_reg]
      | rw [flags_reg]
    try rfl


private theorem prefixFrames (base : Word64) (s : State) :
    PrefixFrame s (afterWidth base s) ∧ PrefixFrame s (afterLargest base s) ∧
    PrefixFrame s (afterTruncated base s) := by
  have nv (r : BitVec 5) (h : 10 ≤ r.toNat) (i : BitVec 5) (hi : i.toNat < 10) : r ≠ i := by
    intro eq; subst r; omega
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩⟩
  all_goals
    intro r hr
    simp only [afterTruncated, afterLargest, afterWidth, jump_reg, flags_reg]
    repeat first
      | rw [move_reg _ _ _ _ _ _ (by decide) (nv r hr _ (by decide))]
      | rw [jump_reg]
      | rw [flags_reg]
    try rfl


private theorem replayCommit (base : Word64) (s : State) (e : Entry base s)
    (w : widthMask s = 0) (l : ¬limit < expectedWord s) (r : ¬window s ≤ wordAt s 0) :
    ∃ t, Fetched (program base) (preCommit base s) (commitTrace base s) t ∧
      t.mem = outputMemory s ∧ NormalReturn s t := by
  obtain ⟨pc, val, cap, mem, amb, out, nv⟩ := preCommitState base s
  let a := preCommit base s
  let b := flags base 132 a (compareFlags (resultWord s) limit)
  let c := jump base (if resultWord s < limit then 136 else 148) b
  have run : a.status = .Running := (congrArg State.status amb).trans e.running
  have image : HasImage base a.mem := by rw [mem]; exact e.image
  have init := prepCommit base s a image run pc val cap
  have frame : PrefixFrame s c := ⟨mem, amb, out, nv⟩
  have finish := finalValue s w l r
  by_cases good : resultWord s < limit
  · have pcC : c.pc = addr base 136 := by
      change addr base (if resultWord s < limit then 136 else 148) = _
      rw [if_pos good]
    have success := successExit base c image run pcC
      (by change a.mem.canWrite (ptr a 3) 8 = true; rw [mem, out]; exact e.outputWritable)
      (by change separate base (4 * words.length) (ptr a 3) 8; rw [out]; exact e.outputCode)
    have endProof := finishSuccessFrame base s c frame e.running (by
      change reference s = .ok (ptr a 7).toNat
      rw [finish, if_pos good, val])
    refine ⟨_, ?_, endProof⟩
    have execution := fetchedJoin init success
    simpa only [commitTrace, if_pos good, show ptr c 3 = ptr s 3 from out] using execution
  · have pcC : c.pc = addr base 148 := by
      change addr base (if resultWord s < limit then 136 else 148) = _
      rw [if_neg good]
    have fail := packetExit base c image run pcC
    have endProof := finishPacketFrame base s c frame e.running (by rw [finish, if_neg good])
    refine ⟨_, ?_, endProof⟩
    simpa only [commitTrace, if_neg good] using fetchedJoin init fail

private theorem replayAll (base : Word64) (s : State) (e : Entry base s) :
    ∃ t, Fetched (program base) s (traceOf base s) t ∧
      t.mem = outputMemory s ∧ NormalReturn s t := by
  have w := replayWidth base s e
  by_cases width : widthMask s = 0
  · have l := replayLargest base s e width
    by_cases large : limit < expectedWord s
    · let u := afterLargest base s
      have pc : u.pc = addr base 156 := by
        change addr base (if limit < expectedWord s then 156 else 36) = _
        rw [if_pos large]
      have tail := argumentExit base u e.image e.running pc
      have status : reference s = .invalidArgument := by
        rw [reference, ← wordDecode_correct, wordDecode, if_neg (fun h => h width)]
        change (if limit < expectedWord s then _ else _) = _
        rw [if_pos large]
      refine ⟨_, ?_, finishArgumentFrame base s u (prefixFrames base s).2.1 e.running status⟩
      simpa only [traceOf, if_pos width, if_pos large, headTrace, largestTrace] using
        fetchedJoin w (fetchedJoin l tail)
    · have tr := replayTruncated base s e width large
      by_cases over : window s ≤ wordAt s 0
      · let u := afterTruncated base s
        have pc : u.pc = addr base 148 := by
          change addr base (if window s ≤ wordAt s 0 then 148 else 56) = _
          rw [if_pos over]
        have tail := packetExit base u e.image e.running pc
        have status : reference s = .invalidPacket := by
          rw [reference, ← wordDecode_correct, wordDecode, if_neg (fun h => h width)]
          change (if limit < expectedWord s then _ else _) = _
          rw [if_neg large, wordResult]
          change (if window s ≤ wordAt s 0 then _ else _) = _
          rw [if_pos over]
        refine ⟨_, ?_, finishPacketFrame base s u (prefixFrames base s).2.2 e.running status⟩
        simpa only [traceOf, if_pos width, if_neg large, if_pos over, headTrace, largestTrace, truncTrace]
          using fetchedJoin w (fetchedJoin l (fetchedJoin tr tail))
      · have c := preCommitReplay base s e width over
        obtain ⟨t, tail, hm, hn⟩ := replayCommit base s e width large over
        refine ⟨t, ?_, hm, hn⟩
        simpa only [traceOf, if_pos width, if_neg large, if_neg over, headTrace, largestTrace, truncTrace]
          using fetchedJoin w (fetchedJoin l (fetchedJoin tr (fetchedJoin c tail)))
  · let u := afterWidth base s
    have pc : u.pc = addr base 156 := by
      change addr base (if widthMask s = 0 then 16 else 156) = _
      rw [if_neg width]
    have tail := argumentExit base u e.image e.running pc
    have status : reference s = .invalidArgument := by
      rw [reference, ← wordDecode_correct, wordDecode, if_pos (show (wordAt s 1 - 8) &&& ~~~24 ≠ 0 from width)]
    refine ⟨_, ?_, finishArgumentFrame base s u (prefixFrames base s).1 e.running status⟩
    simpa only [traceOf, if_neg width, headTrace] using fetchedJoin w tail

private theorem candidateLength (base : Word64) (s : State) : (candidateTrace base s).length ≤ 16 := by
  unfold candidateTrace lowerSites
  by_cases h : pastHalfBelow s <;> by_cases p : upperProhibited s <;>
    by_cases a : aboveHalf s <;> by_cases n : enoughToSubtract s <;>
    simp [h, p, a, n]

private theorem commitLength (base : Word64) (s : State) : (commitTrace base s).length ≤ 5 := by
  unfold commitTrace
  split <;> simp

private theorem traceLength (base : Word64) (s : State) : (traceOf base s).length ≤ 37 := by
  unfold traceOf
  split
  · split
    · simp [headTrace, largestTrace]
    · split
      · simp [headTrace, largestTrace, truncTrace]
      · have h := candidateLength base s
        have j := commitLength base s
        simp only [List.length_append, headTrace, largestTrace, truncTrace,
          List.length_cons, List.length_nil]
        omega
  · simp [headTrace]

private def SafeEvent (base : Word64) (s : State) (event : Event) : Prop :=
    (∃ i : Fin words.length, event.1 = addr base (4 * i.val)) ∧
    (∀ b, event.2.1 = some b → ∃ r : Fin 3, b = (ptr s (BitVec.ofNat 5 r.val), 8)) ∧
    (∀ b, event.2.2 = some b → b = (ptr s 3, 8) ∧ ∃ n, reference s = .ok n)

private theorem safePure (base : Word64) (s : State) (off : Nat)
    (aligned : off % 4 = 0) (bound : off < 164) : SafeEvent base s (atSite base off) := by
  refine ⟨⟨⟨off / 4, by change _ < 41; omega⟩, ?_⟩, ?_, ?_⟩
  · change addr base off = addr base (4 * (off / 4))
    congr 1
    omega
  · simp [atSite]
  · simp [atSite]

private theorem safeRead (base : Word64) (s : State) (off : Nat) (r : Fin 3)
    (aligned : off % 4 = 0) (bound : off < 164) :
    SafeEvent base s (readAt base off (ptr s (BitVec.ofNat 5 r.val))) := by
  obtain ⟨loc, _, _⟩ := safePure base s off aligned bound
  refine ⟨loc, ?_, ?_⟩
  · intro b eq
    exact ⟨r, (Option.some.inj eq).symm⟩
  · simp [readAt]

private theorem safeWrite (base : Word64) (s : State) (hn : ∃ n, reference s = .ok n) :
    SafeEvent base s (storeAt base 136 (ptr s 3)) := by
  obtain ⟨loc, _, _⟩ := safePure base s 136 (by decide) (by decide)
  refine ⟨loc, ?_, ?_⟩
  · simp [storeAt]
  · intro b eq
    exact ⟨(Option.some.inj eq).symm, hn⟩

private theorem safePureList (base : Word64) (s : State) (sites : List Nat)
    (h : ∀ off ∈ sites, off % 4 = 0 ∧ off < 164) :
    ∀ ev ∈ sites.map (atSite base), SafeEvent base s ev := by
  intro ev member
  obtain ⟨off, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨ha, hb⟩ := h off hit
  exact safePure base s off ha hb

private theorem safeCandidate (base : Word64) (s : State) :
    ∀ ev ∈ candidateTrace base s, SafeEvent base s ev := by
  unfold candidateTrace lowerSites
  apply safePureList
  intro off h
  by_cases x : pastHalfBelow s <;> by_cases p : upperProhibited s <;>
    by_cases a : aboveHalf s <;> by_cases n : enoughToSubtract s <;>
    simp [x, p, a, n, List.mem_append] at h <;>
    omega

private theorem safeHead (base : Word64) (s : State) :
    ∀ ev ∈ headTrace base s, SafeEvent base s ev := by
  intro ev h
  simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact safeRead base s 0 1 (by decide) (by decide)
  all_goals exact safePure base s _ (by decide) (by decide)

private theorem safeLargest (base : Word64) (s : State) :
    ∀ ev ∈ largestTrace base s, SafeEvent base s ev := by
  intro ev h
  simp only [largestTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact safeRead base s 16 2 (by decide) (by decide)
  all_goals exact safePure base s _ (by decide) (by decide)

private theorem safeTrunc (base : Word64) (s : State) :
    ∀ ev ∈ truncTrace base s, SafeEvent base s ev := by
  intro ev h
  simp only [truncTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact safePure base s _ (by decide) (by decide)
  · exact safePure base s _ (by decide) (by decide)
  · exact safeRead base s 44 0 (by decide) (by decide)
  all_goals exact safePure base s _ (by decide) (by decide)

private theorem safeTail (base : Word64) (s : State)
    (w : widthMask s = 0) (l : ¬ limit < expectedWord s) (tr : ¬ window s ≤ wordAt s 0) :
    ∀ ev ∈ commitTrace base s, SafeEvent base s ev := by
  intro ev h
  simp only [commitTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | h
  · exact safePure base s _ (by decide) (by decide)
  · exact safePure base s _ (by decide) (by decide)
  · by_cases good : resultWord s < limit
    · rw [if_pos good] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact safeWrite base s ⟨(resultWord s).toNat, by rw [finalValue s w l tr, if_pos good]⟩
      · exact safePure base s _ (by decide) (by decide)
      · exact safePure base s _ (by decide) (by decide)
    · rw [if_neg good] at h
      exact safePureList base s [148, 152] (by intro off hit; simp at hit; omega) ev h

private theorem traceSafe (base : Word64) (s : State) : SafeTrace base s (traceOf base s) := by
  refine ⟨traceLength base s, ?_⟩
  intro ev member
  change SafeEvent base s ev
  simp only [traceOf, List.mem_append] at member
  rcases member with h | h
  · exact safeHead base s ev h
  · by_cases w : widthMask s = 0
    · rw [if_pos w] at h
      rcases List.mem_append.mp h with head | rest
      · exact safeLargest base s ev head
      · by_cases l : limit < expectedWord s
        · rw [if_pos l] at rest
          exact safePureList base s [156,160] (by intro off hit; simp at hit; omega) ev rest
        · rw [if_neg l] at rest
          rcases List.mem_append.mp rest with head | rest
          · exact safeTrunc base s ev head
          · by_cases tr : window s ≤ wordAt s 0
            · rw [if_pos tr] at rest
              exact safePureList base s [148,152] (by intro off hit; simp at hit; omega) ev rest
            · rw [if_neg tr] at rest
              rcases List.mem_append.mp rest with body | finish
              · exact safeCandidate base s ev body
              · exact safeTail base s w l tr ev finish
    · rw [if_neg w] at h
      exact safePureList base s [156,160] (by intro off hit; simp at hit; omega) ev h

private theorem tracePublic (base : Word64) (s t : State) (h : SamePublicInputs base s t) :
    traceOf base s = traceOf base t := by
  obtain ⟨_, _, addresses, values, _⟩ := h
  have p0 : ptr s 0 = ptr t 0 := addresses 0
  have p1 : ptr s 1 = ptr t 1 := addresses 1
  have p2 : ptr s 2 = ptr t 2 := addresses 2
  have p3 : ptr s 3 = ptr t 3 := addresses 3
  have v0 : wordAt s 0 = wordAt t 0 := values 0
  have v1 : wordAt s 1 = wordAt t 1 := values 1
  have v2 : wordAt s 2 = wordAt t 2 := values 2
  have wm : widthMask s = widthMask t := by simp only [widthMask, v1]
  have ew : expectedWord s = expectedWord t := by simp only [expectedWord, v2]
  have wi : window s = window t := by simp only [window, v1]
  have hw : half s = half t := by simp only [half, wi]
  have cand : candidateWord s = candidateWord t := by
    simp only [candidateWord, shiftedExpected, ew, v1, v0]
  have below : pastHalfBelow s ↔ pastHalfBelow t := by
    simp only [pastHalfBelow, ew, cand, hw]
  have forbidden : upperProhibited s ↔ upperProhibited t := by
    simp only [upperProhibited, cand, wi]
  have above : aboveHalf s ↔ aboveHalf t := by
    simp only [aboveHalf, ew, cand, hw]
  have enough : enoughToSubtract s ↔ enoughToSubtract t := by
    simp only [enoughToSubtract, cand, wi]
  have result : resultWord s = resultWord t := by
    unfold resultWord
    by_cases h : pastHalfBelow s ∨ upperProhibited s
    · have k := (or_congr below forbidden).mp h
      rw [if_pos h, if_pos k]
      by_cases h' : aboveHalf s ∧ enoughToSubtract s
      · have k' := (and_congr above enough).mp h'
        simp only [if_pos h', if_pos k', cand, wi]
      · have k' := mt (and_congr above enough).mpr h'
        simp only [if_neg h', if_neg k', cand]
    · have k := mt (or_congr below forbidden).mpr h
      simp only [if_neg h, if_neg k, cand, wi]
  have candidates : candidateTrace base s = candidateTrace base t := by
    unfold candidateTrace lowerSites
    by_cases h : pastHalfBelow s <;> by_cases p : upperProhibited s <;>
      by_cases a : aboveHalf s <;> by_cases n : enoughToSubtract s
    all_goals simp only [h, p, a, n, ← below, ← forbidden, ← above, ← enough,
      if_true, if_false, true_or, false_or]
  have commits : commitTrace base s = commitTrace base t := by
    unfold commitTrace
    by_cases h : resultWord s < limit
    · have k : resultWord t < limit := result ▸ h
      simp only [if_pos h, if_pos k, p3]
    · have k : ¬resultWord t < limit := result ▸ h
      simp only [if_neg h, if_neg k]
  simp only [traceOf, headTrace, largestTrace, truncTrace, wm, ew, wi, v0,
    p0, p1, p2, candidates, commits]


theorem equal : Contract ∧ PublicTrace := by
  constructor
  · intro base s e
    obtain ⟨t, run, mem, normal⟩ := replayAll base s e
    exact ⟨t, _, run, mem, normal, traceSafe base s⟩
  · intro base s t same
    obtain ⟨s', a, _, hs⟩ := replayAll base s same.1
    obtain ⟨t', b, _, ht⟩ := replayAll base t same.2.1
    rw [← tracePublic base s t same] at b
    exact ⟨s', t', _, a, b, hs, ht⟩

end Quic.PNDecode.ARM64
