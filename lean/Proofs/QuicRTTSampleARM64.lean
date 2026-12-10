import Std.Tactic.BVDecide
import Requirements.QuicRTTSampleARM64
import Proofs.QuicRTTSampleReference

namespace Quic.RTTSample.ARM64

open Arm64

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .str .X64 (.gpr 1) (.Offset (.gpr 0) 2256),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 2288),
   .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false,
   .bCond .NE 32,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 3) 0),
   .str .X64 (.gpr 9) (.Offset (.gpr 0) 2288),
   .str .X64 (.gpr 1) (.Offset (.gpr 0) 2264),
   .str .X64 (.gpr 1) (.Offset (.gpr 0) 2272),
   .bitfield .W64 .UBFM (.gpr 9) (.gpr 1) 1 63,
   .str .X64 (.gpr 9) (.Offset (.gpr 0) 2280),
   .b 136,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 2264),
   .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 9) (.gpr 1) (.gpr 9) .CC,
   .str .X64 (.gpr 9) (.Offset (.gpr 0) 2264),
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 72),
   .logicalImm .W64 .ANDS .xzr (.gpr 10) 8,
   .bCond .EQ 16,
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 2096),
   .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 10) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 10) .CC,
   .addSubShift .W64 .SUB (.gpr 10) (.gpr 1) (.gpr 9) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 2) .LSL 0,
   .bCond .CC 8,
   .addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 2) .LSL 0,
   .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) 2272),
   .addSubShift .W64 .SUBS (.gpr 13) (.gpr 12) (.gpr 1) .LSL 0,
   .condSelect .W64 .CSNEG (.gpr 13) (.gpr 13) (.gpr 13) .CS,
   .ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 0) 2280),
   .addSubShift .W64 .SUB (.gpr 15) (.gpr 14) (.gpr 14) .LSR 2,
   .addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 13) .LSR 2,
   .logicalImm .W64 .AND (.gpr 14) (.gpr 14) 3,
   .logicalImm .W64 .AND (.gpr 13) (.gpr 13) 3,
   .addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0,
   .addSubCarry .W64 .SUB (.gpr 15) (.gpr 15) .xzr,
   .str .X64 (.gpr 15) (.Offset (.gpr 0) 2280),
   .addSubShift .W64 .SUB (.gpr 15) (.gpr 12) (.gpr 12) .LSR 3,
   .addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 1) .LSR 3,
   .logicalImm .W64 .AND (.gpr 12) (.gpr 12) 7,
   .logicalImm .W64 .AND (.gpr 1) (.gpr 1) 7,
   .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 12) .LSL 0,
   .addSubCarry .W64 .SUB (.gpr 15) (.gpr 15) .xzr,
   .str .X64 (.gpr 15) (.Offset (.gpr 0) 2272),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

private def instruction (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

private theorem imageDecodes : words.map decode = instructions.map some := by decide +kernel

private theorem decoded (i : Fin words.length) :
    decode words[i.val] = some (instruction i) := by
  have same := congrArg (fun ws : List (Option Instr) => ws[i.val]?) imageDecodes
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt), Option.map_some,
    Option.some.injEq] at same
  exact same

private theorem fetchInstruction {base : Word} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) = some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  simp only [program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
  rfl

private theorem fetchedOne (base : Word) (s : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val)) :
    Fetched (program base) s [observe s (instruction i)]
      ((program base).evalInst (instruction i) s) :=
  .next running (pc ▸ fetchInstruction loaded i) (.done _)

private theorem fetchedJoin {prog : Program} {s t u : State} {a b : List TraceEvent}
    (h : Fetched prog s a t) (h' : Fetched prog t b u) : Fetched prog s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private def put (base : Word) (off : Nat) (s : State) (r : BitVec 5) (v : Word) : State :=
  (s.writeReg64 (.gpr r) v).setPC (relativeAddress base off)

private def jump (base : Word) (off : Nat) (s : State) : State :=
  s.setPC (relativeAddress base off)

private def setFlags (base : Word) (off : Nat) (s : State) (flags : PState) : State :=
  (s.setPState flags).setPC (relativeAddress base off)

private def pureAt (base : Word) (off : Nat) : TraceEvent :=
  (relativeAddress base off, none, none)

private theorem stableCell (m : Memory) (p a value : Word)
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

private theorem stableAll {m n : Memory} (a : Word) (width : Nat)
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

private theorem wordStable (m : Memory) (p a value : Word) (apart : Apart a 8 p 8) :
    (m.write64 p value).canRead a 8 = m.canRead a 8 ∧
    (m.write64 p value).canWrite a 8 = m.canWrite a 8 ∧
    (m.write64 p value).read64 a = m.read64 a := by
  have cells (i : Nat) (hi : i < 8) := stableCell m p (a + BitVec.ofNat 64 i) value
    (fun j hj => apart i hi j hj)
  have ⟨perm, lazy⟩ := stableAll a 8 cells
  simp only [Memory.canRead, Memory.canWrite, perm, lazy]
  simp only [true_and, Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
    cells 6 (by decide), cells 7 (by decide)]

private theorem offsetApart (conn a : Word) (offset : Nat) (bound : offset + 8 ≤ connectionSize)
    (separate : Apart conn connectionSize a n) :
    Apart a n (conn + BitVec.ofNat 64 offset) 8 := by
  intro i hi j hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact separate (offset + j) (by omega) i hi eq.symm

private theorem fieldsApart (conn : Word) (a b : Nat)
    (bounds : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 ≤ 0x9d8) (hb : b + 8 ≤ 0x9d8) :
    Apart (conn + BitVec.ofNat 64 a) 8 (conn + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have cancel : ∀ x y : Word, conn + x = conn + y → x = y := by intro x y h; bv_decide
  have h := congrArg BitVec.toNat (cancel _ _ eq)
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Apart base (4 * words.length) p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 47 := i.isLt
    exact apart (4 * i.val + j) (by change _ < 188; omega) k hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

private theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

private def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a.toNat = b.toNat) := by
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

private def readAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, some (a, 8), none)

private def writeAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, none, some (a, 8))

private theorem replayOne (base : Word) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val))
    (ev : observe s (instruction i) = event)
    (exec : (program base).evalInst (instruction i) s = t) :
    Fetched (program base) s [event] t := by
  simpa only [ev, exec] using fetchedOne base s i loaded running pc

private theorem advanceAt (base : Word) (s : State) (off : Nat)
    (pc : s.pc = relativeAddress base off) :
    s.advancePC = jump base (off + 4) s := by
  simp only [State.advancePC, jump, State.setPC, pc, relativeAddress, BitVec.ofNat_add,
    BitVec.add_assoc]

private theorem jumpBy (base : Word) (s : State) (off to : Nat) (delta : Word)
    (pc : s.pc = relativeAddress base off)
    (displacement : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 to) :
    s.setPC (s.pc + delta) = jump base to s := by
  simp only [jump, pc, relativeAddress, BitVec.add_assoc, displacement]

private def store (base : Word) (off : Nat) (s : State) (a v : Word) : State :=
  (s.setMem (s.mem.write64 a v)).setPC (relativeAddress base off)

private theorem cmnZero (a : Word) : (AddWithCarry64 a (1 : Word) false).2.z = decide (a = unset) := by
  have h : (AddWithCarry64 a (1 : Word) false).2.z = (a + 1#64 == 0#64) := by
    change (((0#65 + (1#65 + a.setWidth 65)).setWidth 64) == 0#64) = _
    simp [BitVec.setWidth_add, BitVec.add_comm]
  rw [h]
  clear h
  change (a + 1#64 == 0#64) = decide (a = 0xffffffffffffffff#64)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_decide

private theorem cmn (base : Word) (s : State) (a : BitVec 5) :
    (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr a) 1 false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr a)) (1 : Word) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, State.writeReg64]

private theorem bne (base : Word) (s : State) (delta : Word)
    (zero : s.pstate.z = true) :
    (program base).evalInst (.bCond .NE delta) s = s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, zero]

private theorem initializeShift (base : Word) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 1) 1 63) s =
      (s.writeReg64 (.gpr 9) (s.readReg64 (.gpr 1) >>> (1 : Nat))).advancePC := by
  have shift (v w : Word) : evalBitfield .W64 .UBFM v w 1 63 = w >>> (1 : Nat) := rfl
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, shift]

private theorem moveStatus (base : Word) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s =
      (s.writeReg64 (.gpr 0) status).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, status]

private theorem preserveImage {base : Word} {s : State} (entry : Entry base s)
    (m : Memory) (off : Word) (v : Word) (room : off.toNat + 8 ≤ connectionSize) (h : HasImage base m) :
    HasImage base (m.write64 (conn s + off) v) := by
  apply stableImage _ _ _ _ h
  have separated := offsetApart _ _ off.toNat room entry.separateCode
  simpa only [BitVec.ofNat_toNat] using separated

private theorem inputApart (conn a off : Word) (room : off.toNat + 8 ≤ connectionSize)
    (separate : Apart conn connectionSize a n) : Apart a n (conn + off) 8 := by
  simpa only [BitVec.ofNat_toNat] using offsetApart conn a off.toNat room separate

private theorem fieldApart (conn a b : Word)
    (bounds : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ connectionSize) (hb : b.toNat + 8 ≤ connectionSize) :
    Apart (conn + a) 8 (conn + b) 8 := by
  simpa only [BitVec.ofNat_toNat] using fieldsApart conn a.toNat b.toNat bounds ha hb

private theorem zeroBase (base : Word) : relativeAddress base 0 = base := BitVec.add_zero _

-- Initialization, from fetched entry to the architecture return address.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem initializes (base : Word) (s : State) (e : Entry base s) (init : (before s).first = unset) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 47 := by
  let q1 := put base 4 s 1 (latest s)
  let m2 := (s.mem).write64 (conn s + latestOffset) (latest s)
  let q2 := jump base 8 (q1.setMem m2)
  let q3 := put base 12 q2 9 (before s).first
  let q4 := setFlags base 16 q3 (AddWithCarry64 (before s).first (1 : Word) false).2
  let q5 := jump base 20 q4
  let q6 := put base 24 q5 9 (now s)
  let m7 := (m2).write64 (conn s + firstOffset) (now s)
  let q7 := jump base 28 (q6.setMem m7)
  let m8 := (m7).write64 (conn s + minimumOffset) (latest s)
  let q8 := jump base 32 (q7.setMem m8)
  let m9 := (m8).write64 (conn s + smoothedOffset) (latest s)
  let q9 := jump base 36 (q8.setMem m9)
  let q10 := put base 40 q9 9 (latest s >>> (1 : Nat))
  let m11 := (m9).write64 (conn s + varianceOffset) (latest s >>> (1 : Nat))
  let q11 := jump base 44 (q10.setMem m11)
  let q12 := jump base 180 q11
  let q13 := put base 184 q12 0 status
  let q14 := q13.setPC (s.readReg64 (.gpr 30))
  have im2 := preserveImage e (s.mem) latestOffset (latest s) (by decide) e.image
  have im7 := preserveImage e (m2) firstOffset (now s) (by decide) im2
  have im8 := preserveImage e (m7) minimumOffset (latest s) (by decide) im7
  have im9 := preserveImage e (m8) smoothedOffset (latest s) (by decide) im8
  have im11 := preserveImage e (m9) varianceOffset (latest s >>> (1 : Nat)) (by decide) im9
  have stackRead : m2.canRead (nowPtr s) 8 = true ∧ m2.read64 (nowPtr s) = now s := by
    have h := wordStable s.mem (conn s + latestOffset) (nowPtr s) (latest s)
      (inputApart _ _ latestOffset (by decide) e.separateNow)
    exact ⟨h.1.trans e.readNow, h.2.2⟩
  have firstRead : m2.canRead (conn s + firstOffset) 8 = true ∧
      m2.read64 (conn s + firstOffset) = (before s).first := by
    have h := wordStable s.mem (conn s + latestOffset) (conn s + firstOffset) (latest s)
      (fieldApart (conn s) firstOffset latestOffset (by decide) (by decide) (by decide))
    exact ⟨h.1.trans e.readFirst, h.2.2⟩
  have firstWrite : m2.canWrite (conn s + firstOffset) 8 = true := by
    exact (wordStable s.mem (conn s + latestOffset) (conn s + firstOffset) (latest s)
      (fieldApart (conn s) firstOffset latestOffset (by decide) (by decide) (by decide))).2.1.trans e.writeFirst
  have minWrite : m7.canWrite (conn s + minimumOffset) 8 = true := by
    change (m2.write64 (conn s + firstOffset) (now s)).canWrite (conn s + minimumOffset) 8 = true
    rw [(wordStable m2 _ _ _ (fieldApart (conn s) minimumOffset firstOffset (by decide) (by decide) (by decide))).2.1]
    exact (wordStable s.mem _ _ _ (fieldApart (conn s) minimumOffset latestOffset (by decide) (by decide) (by decide))).2.1.trans e.writeMinimum
  have smoothWrite : m8.canWrite (conn s + smoothedOffset) 8 = true := by
    change (m7.write64 (conn s + minimumOffset) (latest s)).canWrite (conn s + smoothedOffset) 8 = true
    rw [(wordStable m7 _ _ _ (fieldApart (conn s) smoothedOffset minimumOffset (by decide) (by decide) (by decide))).2.1]
    change (m2.write64 (conn s + firstOffset) (now s)).canWrite (conn s + smoothedOffset) 8 = true
    rw [(wordStable m2 _ _ _ (fieldApart (conn s) smoothedOffset firstOffset (by decide) (by decide) (by decide))).2.1]
    exact (wordStable s.mem _ _ _ (fieldApart (conn s) smoothedOffset latestOffset (by decide) (by decide) (by decide))).2.1.trans e.writeSmooth
  have varWrite : m9.canWrite (conn s + varianceOffset) 8 = true := by
    change (m8.write64 (conn s + smoothedOffset) (latest s)).canWrite (conn s + varianceOffset) 8 = true
    rw [(wordStable m8 _ _ _ (fieldApart (conn s) varianceOffset smoothedOffset (by decide) (by decide) (by decide))).2.1]
    change (m7.write64 (conn s + minimumOffset) (latest s)).canWrite (conn s + varianceOffset) 8 = true
    rw [(wordStable m7 _ _ _ (fieldApart (conn s) varianceOffset minimumOffset (by decide) (by decide) (by decide))).2.1]
    change (m2.write64 (conn s + firstOffset) (now s)).canWrite (conn s + varianceOffset) 8 = true
    rw [(wordStable m2 _ _ _ (fieldApart (conn s) varianceOffset firstOffset (by decide) (by decide) (by decide))).2.1]
    exact (wordStable s.mem _ _ _ (fieldApart (conn s) varianceOffset latestOffset (by decide) (by decide) (by decide))).2.1.trans e.writeVar
  have one : Fetched (program base) s [readAt base 0 (latestPtr s)] q1 := by
    apply replayOne base s q1 ⟨0, by decide⟩ e.image e.running (by change s.pc = relativeAddress base 0; rw [zeroBase]; exact e.pc)
    · change (s.pc, some (latestPtr s + 0, 8), none) = _
      simp [e.pc, readAt, zeroBase]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
      rw [wordLoad base s 1 1 0 (by change s.mem.canRead (latestPtr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact e.readLatest)]
      rw [advanceAt base _ 0 (by simpa only [zeroBase] using e.pc)]
      change put base 4 s 1 (s.mem.read64 (latestPtr s + 0#64)) = _
      rw [BitVec.add_zero]
      rfl
  have two : Fetched (program base) q1 [writeAt base 4 (conn s + latestOffset)] q2 := by
    apply replayOne base q1 q2 ⟨1, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.str .X64 (.gpr 1) (.Offset (.gpr 0) 0x8d0)) q1 = _
      rw [wordStore base q1 1 0 0x8d0 e.writeLatest]
      rw [advanceAt base _ 4 rfl]
      rfl
  have three : Fetched (program base) q2 [readAt base 8 (conn s + firstOffset)] q3 := by
    apply replayOne base q2 q3 ⟨2, by decide⟩ im2 e.running rfl
    · rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0x8f0)) q2 = _
      rw [wordLoad base q2 9 0 0x8f0 firstRead.1]
      rw [advanceAt base _ 8 rfl]
      change put base 12 q2 9 (m2.read64 (conn s + firstOffset)) = _
      rw [firstRead.2]
  have four : Fetched (program base) q3 [pureAt base 12] q4 := by
    apply replayOne base q3 q4 ⟨3, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) q3 = _
    rw [cmn, advanceAt base _ 12 rfl]
    rfl
  have five : Fetched (program base) q4 [pureAt base 16] q5 := by
    apply replayOne base q4 q5 ⟨4, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.bCond .NE 32) q4 = _
    rw [bne base q4 32 (by change (AddWithCarry64 (before s).first 1 false).2.z = true; rw [cmnZero, init]; decide)]
    exact advanceAt base q4 16 rfl
  have six : Fetched (program base) q5 [readAt base 20 (nowPtr s)] q6 := by
    apply replayOne base q5 q6 ⟨5, by decide⟩ im2 e.running rfl
    · change (q5.pc, some (nowPtr s + 0, 8), none) = _
      rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 3) 0)) q5 = _
      rw [wordLoad base q5 9 3 0 (by change m2.canRead (nowPtr s + 0) 8 = true; rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero]; exact stackRead.1)]
      rw [advanceAt base _ 20 rfl]
      change put base 24 q5 9 (m2.read64 (nowPtr s + 0)) = _
      rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero, stackRead.2]
  have seven : Fetched (program base) q6 [writeAt base 24 (conn s + firstOffset)] q7 := by
    apply replayOne base q6 q7 ⟨6, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0x8f0)) q6 = _
    rw [wordStore base q6 9 0 0x8f0 firstWrite]
    rw [advanceAt base _ 24 rfl]
    rfl
  have eight : Fetched (program base) q7 [writeAt base 28 (conn s + minimumOffset)] q8 := by
    apply replayOne base q7 q8 ⟨7, by decide⟩ im7 e.running rfl rfl
    change (program base).evalInst (.str .X64 (.gpr 1) (.Offset (.gpr 0) 0x8d8)) q7 = _
    rw [wordStore base q7 1 0 0x8d8 minWrite]
    rw [advanceAt base _ 28 rfl]
    rfl
  have nine : Fetched (program base) q8 [writeAt base 32 (conn s + smoothedOffset)] q9 := by
    apply replayOne base q8 q9 ⟨8, by decide⟩ im8 e.running rfl rfl
    change (program base).evalInst (.str .X64 (.gpr 1) (.Offset (.gpr 0) 0x8e0)) q8 = _
    rw [wordStore base q8 1 0 0x8e0 smoothWrite]
    rw [advanceAt base _ 32 rfl]
    rfl
  have ten : Fetched (program base) q9 [pureAt base 36] q10 := by
    apply replayOne base q9 q10 ⟨9, by decide⟩ im9 e.running rfl rfl
    change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 1) 1 63) q9 = _
    rw [initializeShift, advanceAt base _ 36 rfl]
    rfl
  have eleven : Fetched (program base) q10 [writeAt base 40 (conn s + varianceOffset)] q11 := by
    apply replayOne base q10 q11 ⟨10, by decide⟩ im9 e.running rfl rfl
    change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0x8e8)) q10 = _
    rw [wordStore base q10 9 0 0x8e8 varWrite]
    rw [advanceAt base _ 40 rfl]
    rfl
  have twelve : Fetched (program base) q11 [pureAt base 44] q12 := by
    apply replayOne base q11 q12 ⟨11, by decide⟩ im11 e.running rfl rfl
    change q11.setPC (q11.pc + 136) = _
    exact jumpBy base q11 44 180 136 rfl (by decide)
  have thirteen : Fetched (program base) q12 [pureAt base 180] q13 := by
    apply replayOne base q12 q13 ⟨45, by decide⟩ im11 e.running rfl rfl
    change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) q12 = _
    rw [moveStatus, advanceAt base _ 180 rfl]
    rfl
  have fourteen : Fetched (program base) q13 [pureAt base 184] q14 := by
    apply replayOne base q13 q14 ⟨46, by decide⟩ im11 e.running rfl rfl
    rfl
  refine ⟨q14, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, init, if_true]
    have replay := fetchedJoin one (fetchedJoin two (fetchedJoin three (fetchedJoin four (fetchedJoin five
      (fetchedJoin six (fetchedJoin seven (fetchedJoin eight (fetchedJoin nine
      (fetchedJoin ten (fetchedJoin eleven (fetchedJoin twelve (fetchedJoin thirteen fourteen))))))))))))
    exact replay
  · rw [referenceMemory, firstEstimate _ _ _ _ _ _ init]
    change m11 = writeEstimate Memory.write64 s.mem (conn s) (decide ((before s).first = unset)) _
    simp only [init, decide_true, writeEstimate, if_true, m11, m9, m8, m7, m2]
  · unfold NormalReturn
    refine ⟨rfl, rfl, e.running, ?_, ?_, rfl⟩
    · simp [conn, q14, q13, put, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    · intro r h0 h1 _ h9 _ _ _ _ _
      change r ≠ 0#5 at h0
      change r ≠ 1#5 at h1
      change r ≠ 9#5 at h9
      simp [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1,
        put, jump, setFlags, State.setPC, State.setMem, State.setPState,
        State.writeReg64, RegFile.write, RegFile.read, h0, h1, h9]
  · simp [expectedTrace, init]

private abbrev reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

private theorem subWithCarry64 (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem addNoCarry (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem subShift (base : Word) (s : State) (d a b : BitVec 5) (sh : ShiftType) (n : Nat) :
    (program base).evalInst (.addSubShift .W64 .SUB (.gpr d) (.gpr a) (.gpr b) sh n) s =
      (s.writeReg64 (.gpr d) (reg s a - shift64 (reg s b) sh n)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, State.readReg, evalAddSub, shiftVal,
    State.writeReg64, subWithCarry64]

private theorem addShift (base : Word) (s : State) (d a b : BitVec 5) (sh : ShiftType) (n : Nat) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) sh n) s =
      (s.writeReg64 (.gpr d) (reg s a + shift64 (reg s b) sh n)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, State.readReg, evalAddSub, shiftVal,
    State.writeReg64, addNoCarry]

private theorem subSet (base : Word) (s : State) (d : Reg) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS d (.gpr a) (.gpr b) .LSL 0) s =
      ((s.writeReg64 d (reg s a - reg s b)).setPState (compareFlags (reg s a) (reg s b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, State.readReg, evalAddSub, shiftVal,
    shift64, subWithCarry64, compareFlags]

private theorem compare (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (reg s a) (reg s b))).advancePC := by
  rw [subSet]
  rfl

private theorem condSelect (base : Word) (s : State) (dst a b : BitVec 5) (x y : Word)
    (cmp : s.pstate = compareFlags x y) :
    (program base).evalInst (.condSelect .W64 .CSEL (.gpr dst) (.gpr a) (.gpr b) .CC) s =
      (s.writeReg64 (.gpr dst) (if x.toNat < y.toNat then reg s a else reg s b)).advancePC := by
  by_cases lt : x.toNat < y.toNat <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, State.writeReg, State.readReg,
      ConditionHolds, cmp, compareCarry, lt, Nat.not_le_of_gt, Nat.le_of_not_gt]

private theorem condNeg (base : Word) (s : State) (d : BitVec 5) (a b : Word)
    (cmp : s.pstate = compareFlags a b) (value : reg s d = a - b) :
    (program base).evalInst (.condSelect .W64 .CSNEG (.gpr d) (.gpr d) (.gpr d) .CS) s =
      (s.writeReg64 (.gpr d) (difference a b)).advancePC := by
  have neg : 0#64 - (a - b) = b - a := by
    clear cmp value
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add, BitVec.neg_neg]
    rw [BitVec.add_comm]
  by_cases lt : a.toNat < b.toNat <;>
    simp [Program.evalInst, execInstWithSvc, execCondSelect, State.writeReg, State.readReg,
      ConditionHolds, cmp, compareCarry, value, neg, difference, lt, Nat.not_le_of_gt, Nat.le_of_not_gt]

private theorem andImm (base : Word) (s : State) (d : BitVec 5) (mask : Word) :
    (program base).evalInst (.logicalImm .W64 .AND (.gpr d) (.gpr d) mask) s =
      (s.writeReg64 (.gpr d) (reg s d &&& mask)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, State.readReg, State.writeReg, evalLogical]

private def testFlags (v : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v 8 old).2.getD old

private theorem testConfirmed (base : Word) (s : State) :
    (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 10) 8) s =
      (s.setPState (testFlags (reg s 10) s.pstate)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, testFlags,
    State.readReg, State.writeReg, State.writeReg64, evalLogical]

private theorem testZero (v : Word) (old : PState) : (testFlags v old).z = !confirmed v := by
  change (v &&& 8#64 == 0#64) = !v.getLsbD 3
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have mask (i : Nat) (hi : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [show 8#64 = BitVec.ofNat 64 (2^3) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [hi]
  cases h : v.getLsbD 3
  · simp only [Bool.not_false, iff_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases e : 3 = i
    · subst i; simpa only [decide_true, Bool.and_true] using h
    · simp [e]
  · simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    intro z
    have eq := congrArg (fun x : Word => x.getLsbD 3) z
    change (v &&& 8#64).getLsbD 3 = (0#64).getLsbD 3 at eq
    rw [BitVec.getLsbD_and, h, mask 3 (by decide), BitVec.getLsbD_zero] at eq
    simp at eq

private theorem branchEq (base : Word) (s : State) (off : Word) :
    (program base).evalInst (.bCond .EQ off) s =
      if s.pstate.z then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds]

private theorem branchCC (base : Word) (s : State) (x y delta : Word)
    (cmp : s.pstate = compareFlags x y) :
    (program base).evalInst (.bCond .CC delta) s =
      if x.toNat < y.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  by_cases lt : x.toNat < y.toNat <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, cmp, compareCarry,
      lt, Nat.not_le_of_gt, Nat.le_of_not_gt]

private theorem sbcZero (base : Word) (s : State) (d : BitVec 5) (x y : Word)
    (cmp : s.pstate = compareFlags x y) :
    (program base).evalInst (.addSubCarry .W64 .SUB (.gpr d) (.gpr d) .xzr) s =
      (s.writeReg64 (.gpr d) (reg s d - (if x.toNat < y.toNat then 1 else 0))).advancePC := by
  have sub1 (z : Word) : (AddWithCarry64 z 0xffffffffffffffff#64 false).1 = z - 1#64 := by
    rw [addNoCarry, BitVec.sub_eq_add_neg]
    rfl
  have sub0 (z : Word) : (AddWithCarry64 z 0xffffffffffffffff#64 true).1 = z := by
    change (AddWithCarry64 z (~~~0#64) true).1 = _
    rw [subWithCarry64, BitVec.sub_zero]
  by_cases lt : x.toNat < y.toNat <;>
    simp [Program.evalInst, execInstWithSvc, execAddSubCarry, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, evalAddSub, cmp, compareCarry, lt, Nat.not_le_of_gt,
      Nat.le_of_not_gt, sub1, sub0]


private theorem bneTaken (base : Word) (s : State) (off : Word) (nz : s.pstate.z = false) :
    (program base).evalInst (.bCond .NE off) s = s.setPC (s.pc + off) := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, nz]

private theorem regPutSelf (base : Word) (n : Nat) (s : State) (r : BitVec 5) (w : Word)
    (h : r ≠ 31#5) : reg (put base n s r w) r = w := by
  simp [put, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h]

private theorem regPutOther (base : Word) (n : Nat) (s : State) (d r : BitVec 5) (w : Word)
    (h : r ≠ d) : reg (put base n s d w) r = reg s r := by
  by_cases hd : d = 31#5 <;>
    simp [put, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h, hd]

private theorem logicalShiftZero (v : Word) : shift64 v .LSL 0 = v := by simp [shift64]

private theorem logicalShiftTwo (v : Word) : shift64 v .LSR 2 = v >>> (2 : Nat) := rfl
private theorem logicalShiftThree (v : Word) : shift64 v .LSR 3 = v >>> (3 : Nat) := rfl


set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem repeats (base : Word) (s : State) (e : Entry base s) (later : (before s).first ≠ unset) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 47 := by
  let old := before s
  let sample := latest s
  let low := minWord sample old.minimum
  let conf := confirmedHandshake s
  let raw := delay s
  let maxDelay := cap s
  let delayValue := cappedDelay conf raw maxDelay
  let budget := sample - low
  let adjusted := adjustedSample sample low delayValue
  let diff := difference old.smoothed adjusted
  let var := weighted 2 3 old.variance diff
  let smooth := weighted 3 7 old.smoothed adjusted
  let q1 := put base 4 s 1 (latest s)
  let m2 := (s.mem).write64 (conn s + latestOffset) (latest s)
  let q2 := jump base 8 (q1.setMem m2)
  let q3 := put base 12 q2 9 (before s).first
  let q4 := setFlags base 16 q3 (AddWithCarry64 (before s).first (1 : Word) false).2

  let q5 := jump base 48 q4
  let q6 := put base 52 q5 9 old.minimum
  let q7 := setFlags base 56 q6 (compareFlags sample old.minimum)
  let q8 := put base 60 q7 9 low
  let m9 := m2.write64 (conn s + minimumOffset) low
  let q9 := jump base 64 (q8.setMem m9)
  let q10 := put base 68 q9 2 raw
  let flagWord := s.mem.read64 (conn s + flagsOffset)
  let q11 := put base 72 q10 10 flagWord
  let q12 := setFlags base 76 q11 (testFlags flagWord q11.pstate)
  let capEntry := jump base 80 q12
  let capLoad := put base 84 capEntry 10 maxDelay
  let capCompare := setFlags base 88 capLoad (compareFlags raw maxDelay)
  let capTail := put base 92 capCompare 2 (minWord raw maxDelay)
  let q13 := if conf then capTail else jump base 92 q12
  let q14 := put base 96 q13 10 budget
  let q15 := setFlags base 100 q14 (compareFlags budget delayValue)
  let subtractEntry := jump base 104 q15
  let subtractTail := put base 108 subtractEntry 1 (sample - delayValue)
  let q16 := if budget.toNat < delayValue.toNat then jump base 108 q15 else subtractTail
  let q17 := put base 112 q16 12 old.smoothed
  let q18 := setFlags base 116 (put base 116 q17 13 (old.smoothed - adjusted))
    (compareFlags old.smoothed adjusted)
  let q19 := put base 120 q18 13 diff
  let q20 := put base 124 q19 14 old.variance
  let q21 := put base 128 q20 15 (old.variance - (old.variance >>> (2 : Nat)))
  let q22 := put base 132 q21 15 (old.variance - (old.variance >>> (2 : Nat)) + (diff >>> (2 : Nat)))
  let q23 := put base 136 q22 14 (old.variance &&& 3)
  let q24 := put base 140 q23 13 (diff &&& 3)
  let q25 := setFlags base 144 q24 (compareFlags (diff &&& 3) (old.variance &&& 3))
  let q26 := put base 148 q25 15 var
  let m27 := m9.write64 (conn s + varianceOffset) var
  let q27 := jump base 152 (q26.setMem m27)
  let q28 := put base 156 q27 15 (old.smoothed - (old.smoothed >>> (3 : Nat)))
  let q29 := put base 160 q28 15 (old.smoothed - (old.smoothed >>> (3 : Nat)) + (adjusted >>> (3 : Nat)))
  let q30 := put base 164 q29 12 (old.smoothed &&& 7)
  let q31 := put base 168 q30 1 (adjusted &&& 7)
  let q32 := setFlags base 172 q31 (compareFlags (adjusted &&& 7) (old.smoothed &&& 7))
  let q33 := put base 176 q32 15 smooth
  let m34 := m27.write64 (conn s + smoothedOffset) smooth
  let q34 := jump base 180 (q33.setMem m34)
  let q35 := put base 184 q34 0 status
  let q36 := q35.setPC (s.readReg64 (.gpr 30))
  have im2 := preserveImage e (s.mem) latestOffset (latest s) (by decide) e.image
  have firstRead : m2.canRead (conn s + firstOffset) 8 = true ∧
      m2.read64 (conn s + firstOffset) = (before s).first := by
    have h := wordStable s.mem (conn s + latestOffset) (conn s + firstOffset) (latest s)
      (fieldApart (conn s) firstOffset latestOffset (by decide) (by decide) (by decide))
    exact ⟨h.1.trans e.readFirst, h.2.2⟩

  have im9 := preserveImage e m2 minimumOffset low (by decide) im2
  have im27 := preserveImage e m9 varianceOffset var (by decide) im9
  have im34 := preserveImage e m27 smoothedOffset smooth (by decide) im27
  have minStable := wordStable s.mem (conn s + latestOffset) (conn s + minimumOffset) sample
    (fieldApart (conn s) minimumOffset latestOffset (by decide) (by decide) (by decide))
  have delayStable :=
    (wordStable m2 (conn s + minimumOffset) (delayPtr s) low
      (inputApart _ _ minimumOffset (by decide) e.separateDelay))
  have delayFirstStable :=
    (wordStable s.mem (conn s + latestOffset) (delayPtr s) sample
      (inputApart _ _ latestOffset (by decide) e.separateDelay))
  have rdDelay : m9.canRead (delayPtr s) 8 = true := delayStable.1.trans (delayFirstStable.1.trans e.readDelay)
  have eqDelay : m9.read64 (delayPtr s) = raw := delayStable.2.2.trans delayFirstStable.2.2
  have stableFlags := wordStable s.mem (conn s + latestOffset) (conn s + flagsOffset) sample
    (fieldApart (conn s) flagsOffset latestOffset (by decide) (by decide) (by decide))
  have stableFlagsLater := wordStable m2 (conn s + minimumOffset) (conn s + flagsOffset) low
    (fieldApart (conn s) flagsOffset minimumOffset (by decide) (by decide) (by decide))
  have rdFlags : m9.canRead (conn s + flagsOffset) 8 = true := stableFlagsLater.1.trans (stableFlags.1.trans e.readFlags)
  have eqFlags : m9.read64 (conn s + flagsOffset) = flagWord :=
    stableFlagsLater.2.2.trans stableFlags.2.2
  have stableCap := wordStable s.mem (conn s + latestOffset) (conn s + delayOffset) sample
    (fieldApart (conn s) delayOffset latestOffset (by decide) (by decide) (by decide))
  have stableCapLater := wordStable m2 (conn s + minimumOffset) (conn s + delayOffset) low
    (fieldApart (conn s) delayOffset minimumOffset (by decide) (by decide) (by decide))
  have rdCap : m9.canRead (conn s + delayOffset) 8 = true := stableCapLater.1.trans (stableCap.1.trans e.readCap)
  have eqCap : m9.read64 (conn s + delayOffset) = maxDelay :=
    stableCapLater.2.2.trans stableCap.2.2
  have stableSmooth := wordStable s.mem (conn s + latestOffset) (conn s + smoothedOffset) sample
    (fieldApart (conn s) smoothedOffset latestOffset (by decide) (by decide) (by decide))
  have stableSmoothLater := wordStable m2 (conn s + minimumOffset) (conn s + smoothedOffset) low
    (fieldApart (conn s) smoothedOffset minimumOffset (by decide) (by decide) (by decide))
  have rdSmooth : m9.canRead (conn s + smoothedOffset) 8 = true := stableSmoothLater.1.trans (stableSmooth.1.trans e.readSmooth)
  have eqSmooth : m9.read64 (conn s + smoothedOffset) = old.smoothed :=
    stableSmoothLater.2.2.trans stableSmooth.2.2
  have stableVar := wordStable s.mem (conn s + latestOffset) (conn s + varianceOffset) sample
    (fieldApart (conn s) varianceOffset latestOffset (by decide) (by decide) (by decide))
  have stableVarLater := wordStable m2 (conn s + minimumOffset) (conn s + varianceOffset) low
    (fieldApart (conn s) varianceOffset minimumOffset (by decide) (by decide) (by decide))
  have rdVar : m9.canRead (conn s + varianceOffset) 8 = true := stableVarLater.1.trans (stableVar.1.trans e.readVar)
  have eqVar : m9.read64 (conn s + varianceOffset) = old.variance :=
    stableVarLater.2.2.trans stableVar.2.2

  have wrVar : m9.canWrite (conn s + varianceOffset) 8 = true :=
    stableVarLater.2.1.trans (stableVar.2.1.trans e.writeVar)
  have wrSmooth : m27.canWrite (conn s + smoothedOffset) 8 = true :=
    (wordStable m9 (conn s + varianceOffset) (conn s + smoothedOffset) var
      (fieldApart (conn s) smoothedOffset varianceOffset (by decide) (by decide) (by decide))).2.1.trans
      (stableSmoothLater.2.1.trans (stableSmooth.2.1.trans e.writeSmooth))
  have one : Fetched (program base) s [readAt base 0 (latestPtr s)] q1 := by
    apply replayOne base s q1 ⟨0, by decide⟩ e.image e.running (by change s.pc = relativeAddress base 0; rw [zeroBase]; exact e.pc)
    · change (s.pc, some (latestPtr s + 0, 8), none) = _
      simp [e.pc, readAt, zeroBase]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
      rw [wordLoad base s 1 1 0 (by change s.mem.canRead (latestPtr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact e.readLatest)]
      rw [advanceAt base _ 0 (by simpa only [zeroBase] using e.pc)]
      change put base 4 s 1 (s.mem.read64 (latestPtr s + 0#64)) = _
      rw [BitVec.add_zero]
      rfl
  have two : Fetched (program base) q1 [writeAt base 4 (conn s + latestOffset)] q2 := by
    apply replayOne base q1 q2 ⟨1, by decide⟩ e.image e.running rfl
    · rfl
    · change (program base).evalInst (.str .X64 (.gpr 1) (.Offset (.gpr 0) 0x8d0)) q1 = _
      rw [wordStore base q1 1 0 0x8d0 e.writeLatest]
      rw [advanceAt base _ 4 rfl]
      rfl
  have three : Fetched (program base) q2 [readAt base 8 (conn s + firstOffset)] q3 := by
    apply replayOne base q2 q3 ⟨2, by decide⟩ im2 e.running rfl
    · rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0x8f0)) q2 = _
      rw [wordLoad base q2 9 0 0x8f0 firstRead.1]
      rw [advanceAt base _ 8 rfl]
      change put base 12 q2 9 (m2.read64 (conn s + firstOffset)) = _
      rw [firstRead.2]
  have four : Fetched (program base) q3 [pureAt base 12] q4 := by
    apply replayOne base q3 q4 ⟨3, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) q3 = _
    rw [cmn, advanceAt base _ 12 rfl]
    rfl

  have startLater : Fetched (program base) q4 [pureAt base 16] q5 := by
    apply replayOne base q4 q5 ⟨4, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.bCond .NE 32) q4 = _
    rw [bneTaken base q4 32 (by change (AddWithCarry64 (before s).first 1 false).2.z = false; rw [cmnZero]; exact decide_eq_false later)]
    exact jumpBy base q4 16 48 32 rfl (by decide)
  have loadMin : Fetched (program base) q5 [readAt base 48 (conn s + minimumOffset)] q6 := by
    apply replayOne base q5 q6 ⟨12, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) minimumOffset)) q5 = _
    rw [wordLoad base q5 9 0 minimumOffset (minStable.1.trans e.readMinimum), advanceAt base _ 48 rfl]
    change put base 52 q5 9 (m2.read64 (conn s + minimumOffset)) = _
    rw [minStable.2.2]
    rfl
  have compareMin : Fetched (program base) q6 [pureAt base 52] q7 := by
    apply replayOne base q6 q7 ⟨13, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0) q6 = _
    rw [compare, advanceAt base _ 52 rfl]
    rfl
  have chooseMin : Fetched (program base) q7 [pureAt base 56] q8 := by
    apply replayOne base q7 q8 ⟨14, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.condSelect .W64 .CSEL (.gpr 9) (.gpr 1) (.gpr 9) .CC) q7 = _
    rw [condSelect base q7 9 1 9 sample old.minimum rfl, advanceAt base _ 56 rfl]
    rfl
  have storeMin : Fetched (program base) q8 [writeAt base 60 (conn s + minimumOffset)] q9 := by
    apply replayOne base q8 q9 ⟨15, by decide⟩ im2 e.running rfl rfl
    change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) minimumOffset)) q8 = _
    rw [wordStore base q8 9 0 minimumOffset (minStable.2.1.trans e.writeMinimum), advanceAt base _ 60 rfl]
    rfl
  have loadDelay : Fetched (program base) q9 [readAt base 64 (delayPtr s)] q10 := by
    apply replayOne base q9 q10 ⟨16, by decide⟩ im9 e.running rfl
    · change (q9.pc, some (delayPtr s + 0#64, 8), none) = _
      rw [BitVec.add_zero]
      rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) q9 = _
      rw [wordLoad base q9 2 2 0 (by change m9.canRead (delayPtr s + 0#64) 8 = true; rw [BitVec.add_zero]; exact rdDelay),
        advanceAt base _ 64 rfl]
      change put base 68 q9 2 (m9.read64 (delayPtr s + 0#64)) = _
      rw [BitVec.add_zero, eqDelay]
  have loadFlags : Fetched (program base) q10 [readAt base 68 (conn s + flagsOffset)] q11 := by
    apply replayOne base q10 q11 ⟨17, by decide⟩ im9 e.running rfl rfl
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) flagsOffset)) q10 = _
    rw [wordLoad base q10 10 0 flagsOffset rdFlags, advanceAt base _ 68 rfl]
    change put base 72 q10 10 (m9.read64 (conn s + flagsOffset)) = _
    rw [eqFlags]
  have test : Fetched (program base) q11 [pureAt base 72] q12 := by
    apply replayOne base q11 q12 ⟨18, by decide⟩ im9 e.running rfl rfl
    change (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 10) 8) q11 = _
    rw [testConfirmed, advanceAt base _ 72 rfl]
    rfl
  have capPath :
      Fetched (program base) q12
        ([pureAt base 76] ++ if conf then [readAt base 80 (conn s + delayOffset), pureAt base 84, pureAt base 88] else []) q13 := by
    cases h : conf
    · simp only [h, Bool.false_eq_true, if_false, List.append_nil, q13]
      apply replayOne base q12 _ ⟨19, by decide⟩ im9 e.running rfl rfl
      change (program base).evalInst (.bCond .EQ 16) q12 = _
      rw [branchEq]
      change (if (testFlags flagWord q11.pstate).z then q12.setPC (q12.pc + 16) else q12.advancePC) = _
      rw [testZero]
      change (if !conf then q12.setPC (q12.pc + 16) else q12.advancePC) = _
      rw [h]
      exact jumpBy base q12 76 92 16 rfl (by decide)
    · simp only [h, if_true, q13]
      have branch : Fetched (program base) q12 [pureAt base 76] capEntry := by
        apply replayOne base q12 _ ⟨19, by decide⟩ im9 e.running rfl rfl
        change (program base).evalInst (.bCond .EQ 16) q12 = _
        rw [branchEq]
        change (if (testFlags flagWord q11.pstate).z then q12.setPC (q12.pc + 16) else q12.advancePC) = _
        rw [testZero]
        change (if !conf then q12.setPC (q12.pc + 16) else q12.advancePC) = _
        rw [h]
        exact advanceAt base q12 76 rfl
      have load : Fetched (program base) capEntry [readAt base 80 (conn s + delayOffset)] capLoad := by
        apply replayOne base capEntry _ ⟨20, by decide⟩ im9 e.running rfl rfl
        change (program base).evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) delayOffset)) capEntry = _
        rw [wordLoad base capEntry 10 0 delayOffset rdCap, advanceAt base _ 80 rfl]
        change put base 84 capEntry 10 (m9.read64 (conn s + delayOffset)) = _
        rw [eqCap]
      have cmp : Fetched (program base) capLoad [pureAt base 84] capCompare := by
        apply replayOne base capLoad _ ⟨21, by decide⟩ im9 e.running rfl rfl
        change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 10) .LSL 0) capLoad = _
        rw [compare, advanceAt base _ 84 rfl]
        rfl
      have choose : Fetched (program base) capCompare [pureAt base 88] capTail := by
        apply replayOne base capCompare _ ⟨22, by decide⟩ im9 e.running rfl rfl
        change (program base).evalInst (.condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 10) .CC) capCompare = _
        rw [condSelect base capCompare 2 2 10 raw maxDelay rfl, advanceAt base _ 88 rfl]
        rfl
      exact fetchedJoin branch (fetchedJoin load (fetchedJoin cmp choose))
  have q13PC : q13.pc = relativeAddress base 92 := by cases h : conf <;> simp [q13, h, capTail, put, jump, State.setPC]
  have q13Run : q13.status = .Running := by
    cases h : conf <;> simp only [q13, h, Bool.false_eq_true, if_false, if_true] <;> exact e.running
  have q13Mem : q13.mem = m9 := by
    cases h : conf <;> simp only [q13, h, Bool.false_eq_true, if_false, if_true] <;> rfl
  have q13R0 : reg q13 0 = conn s := by
    cases h : conf <;> simp only [q13, h, Bool.false_eq_true, if_false, if_true] <;> rfl
  have q13R1 : reg q13 1 = sample := by
    cases h : conf <;> simp only [q13, h, Bool.false_eq_true, if_false, if_true] <;> rfl
  have q13R2 : reg q13 2 = delayValue := by
    cases h : conf <;> simp only [q13, delayValue, cappedDelay, h, Bool.false_eq_true, if_false, if_true] <;> rfl
  have q13R9 : reg q13 9 = low := by
    cases h : conf <;> simp only [q13, h, Bool.false_eq_true, if_false, if_true] <;> rfl
  have computeBudget : Fetched (program base) q13 [pureAt base 92] q14 := by
    apply replayOne base q13 q14 ⟨23, by decide⟩ (by rw [q13Mem]; exact im9) q13Run q13PC
    · change (q13.pc, none, none) = _
      rw [q13PC]
      rfl
    · change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 10) (.gpr 1) (.gpr 9) .LSL 0) q13 = _
      rw [subShift, logicalShiftZero]
      have atPC : (q13.writeReg64 (.gpr 10) (reg q13 1 - reg q13 9)).pc = relativeAddress base 92 := by exact q13PC
      rw [advanceAt base _ 92 atPC]
      change put base 96 q13 10 (reg q13 1 - reg q13 9) = _
      rw [q13R1, q13R9]
  have compareBudget : Fetched (program base) q14 [pureAt base 96] q15 := by
    apply replayOne base q14 q15 ⟨24, by decide⟩ (by change HasImage base q13.mem; rw [q13Mem]; exact im9) q13Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 2) .LSL 0) q14 = _
    rw [compare, advanceAt base _ 96 rfl]
    change setFlags base 100 q14 (compareFlags budget (reg q13 2)) = _
    rw [q13R2]
  have q15Image : HasImage base q15.mem := by change HasImage base q13.mem; rw [q13Mem]; exact im9
  have q16Path :
      Fetched (program base) q15
        ([pureAt base 100] ++ if budget.toNat < delayValue.toNat then [] else [pureAt base 104]) q16 := by
    by_cases h : budget.toNat < delayValue.toNat
    · simp only [h, if_true, List.append_nil, q16]
      apply replayOne base q15 _ ⟨25, by decide⟩ q15Image q13Run rfl rfl
      change (program base).evalInst (.bCond .CC 8) q15 = _
      rw [branchCC base q15 budget delayValue 8 rfl, if_pos h]
      exact jumpBy base q15 100 108 8 rfl (by decide)
    · simp only [h, if_false, q16]
      have branch : Fetched (program base) q15 [pureAt base 100] subtractEntry := by
        apply replayOne base q15 _ ⟨25, by decide⟩ q15Image q13Run rfl rfl
        change (program base).evalInst (.bCond .CC 8) q15 = _
        rw [branchCC base q15 budget delayValue 8 rfl, if_neg h]
        exact advanceAt base q15 100 rfl
      have sub : Fetched (program base) subtractEntry [pureAt base 104] subtractTail := by
        apply replayOne base subtractEntry _ ⟨26, by decide⟩ q15Image q13Run rfl rfl
        change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 2) .LSL 0) subtractEntry = _
        rw [subShift, logicalShiftZero, advanceAt base _ 104 rfl]
        change put base 108 subtractEntry 1 (reg q13 1 - reg q13 2) = _
        rw [q13R1, q13R2]
      exact fetchedJoin branch sub
  have q16PC : q16.pc = relativeAddress base 108 := by
    by_cases h : budget.toNat < delayValue.toNat <;> simp only [q16, h, if_true, if_false] <;> rfl
  have q16Run : q16.status = .Running := by
    by_cases h : budget.toNat < delayValue.toNat <;> simp only [q16, h, if_true, if_false] <;> exact q13Run
  have q16Mem : q16.mem = m9 := by
    by_cases h : budget.toNat < delayValue.toNat <;> simp only [q16, h, if_true, if_false] <;> exact q13Mem
  have q16R0 : reg q16 0 = conn s := by
    by_cases h : budget.toNat < delayValue.toNat <;> simp only [q16, h, if_true, if_false] <;> exact q13R0
  have q16R1 : reg q16 1 = adjusted := by
    change reg q16 1 = if budget.toNat < delayValue.toNat then sample else sample - delayValue
    by_cases h : budget.toNat < delayValue.toNat
    · simp only [q16, h, if_true]
      exact q13R1
    · simp only [q16, h, if_false]
      rfl

  have loadSmooth : Fetched (program base) q16 [readAt base 108 (conn s + smoothedOffset)] q17 := by
    apply replayOne base q16 q17 ⟨27, by decide⟩ (by rw [q16Mem]; exact im9) q16Run q16PC
    · change (q16.pc, some (reg q16 0 + smoothedOffset, 8), none) = _
      rw [q16PC, q16R0]
      rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) smoothedOffset)) q16 = _
      rw [wordLoad base q16 12 0 smoothedOffset (by change q16.mem.canRead (reg q16 0 + smoothedOffset) 8 = true; rw [q16Mem, q16R0]; exact rdSmooth)]
      have atPC : (q16.writeReg64 (.gpr 12) (q16.mem.read64 (reg q16 0 + smoothedOffset))).pc =
          relativeAddress base 108 := by exact q16PC
      rw [advanceAt base _ 108 atPC]
      change put base 112 q16 12 (q16.mem.read64 (reg q16 0 + smoothedOffset)) = _
      rw [q16Mem, q16R0, eqSmooth]
  have signedDiff : Fetched (program base) q17 [pureAt base 112] q18 := by
    apply replayOne base q17 q18 ⟨28, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 12) (.gpr 1) .LSL 0) q17 = _
    rw [subSet, advanceAt base _ 112 rfl]
    change setFlags base 116 (put base 116 q17 13 (old.smoothed - reg q16 1))
      (compareFlags old.smoothed (reg q16 1)) = _
    rw [q16R1]
  have absoluteDiff : Fetched (program base) q18 [pureAt base 116] q19 := by
    apply replayOne base q18 q19 ⟨29, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.condSelect .W64 .CSNEG (.gpr 13) (.gpr 13) (.gpr 13) .CS) q18 = _
    rw [condNeg base q18 13 old.smoothed adjusted rfl rfl, advanceAt base _ 116 rfl]
    rfl

  have loadVar : Fetched (program base) q19 [readAt base 120 (conn s + varianceOffset)] q20 := by
    apply replayOne base q19 q20 ⟨30, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl
    · change (q19.pc, some (reg q16 0 + varianceOffset, 8), none) = _
      rw [q16R0]
      rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 0) varianceOffset)) q19 = _
      rw [wordLoad base q19 14 0 varianceOffset (by change q16.mem.canRead (reg q16 0 + varianceOffset) 8 = true; rw [q16Mem, q16R0]; exact rdVar),
        advanceAt base _ 120 rfl]
      change put base 124 q19 14 (q16.mem.read64 (reg q16 0 + varianceOffset)) = _
      rw [q16Mem, q16R0, eqVar]
  have subtractVarHigh : Fetched (program base) q20 [pureAt base 124] q21 := by
    apply replayOne base q20 q21 ⟨31, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 15) (.gpr 14) (.gpr 14) .LSR 2) q20 = _
    rw [subShift, logicalShiftTwo, advanceAt base _ 124 rfl]
    rfl
  have addDiffHigh : Fetched (program base) q21 [pureAt base 128] q22 := by
    apply replayOne base q21 q22 ⟨32, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 13) .LSR 2) q21 = _
    rw [addShift, logicalShiftTwo, advanceAt base _ 128 rfl]
    rfl
  have maskVar : Fetched (program base) q22 [pureAt base 132] q23 := by
    apply replayOne base q22 q23 ⟨33, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.logicalImm .W64 .AND (.gpr 14) (.gpr 14) 3) q22 = _
    rw [andImm, advanceAt base _ 132 rfl]
    rfl
  have maskDiff : Fetched (program base) q23 [pureAt base 136] q24 := by
    apply replayOne base q23 q24 ⟨34, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.logicalImm .W64 .AND (.gpr 13) (.gpr 13) 3) q23 = _
    rw [andImm, advanceAt base _ 136 rfl]
    rfl
  have compareVarRem : Fetched (program base) q24 [pureAt base 140] q25 := by
    apply replayOne base q24 q25 ⟨35, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) q24 = _
    rw [compare, advanceAt base _ 140 rfl]
    rfl
  have completeVar : Fetched (program base) q25 [pureAt base 144] q26 := by
    apply replayOne base q25 q26 ⟨36, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl rfl
    change (program base).evalInst (.addSubCarry .W64 .SUB (.gpr 15) (.gpr 15) .xzr) q25 = _
    rw [sbcZero base q25 15 (diff &&& 3) (old.variance &&& 3) rfl, advanceAt base _ 144 rfl]
    rfl

  have storeVar : Fetched (program base) q26 [writeAt base 148 (conn s + varianceOffset)] q27 := by
    apply replayOne base q26 q27 ⟨37, by decide⟩ (by change HasImage base q16.mem; rw [q16Mem]; exact im9) q16Run rfl
    · change (q26.pc, none, some (reg q16 0 + varianceOffset, 8)) = _
      rw [q16R0]
      rfl
    · change (program base).evalInst (.str .X64 (.gpr 15) (.Offset (.gpr 0) varianceOffset)) q26 = _
      rw [wordStore base q26 15 0 varianceOffset (by change q16.mem.canWrite (reg q16 0 + varianceOffset) 8 = true; rw [q16Mem, q16R0]; exact wrVar),
        advanceAt base _ 148 rfl]
      change jump base 152 (q26.setMem (q16.mem.write64 (reg q16 0 + varianceOffset) var)) = _
      rw [q16Mem, q16R0]
  have subtractSmoothHigh : Fetched (program base) q27 [pureAt base 152] q28 := by
    apply replayOne base q27 q28 ⟨38, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 15) (.gpr 12) (.gpr 12) .LSR 3) q27 = _
    rw [subShift, logicalShiftThree, advanceAt base _ 152 rfl]
    rfl
  have addAdjustedHigh : Fetched (program base) q28 [pureAt base 156] q29 := by
    apply replayOne base q28 q29 ⟨39, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 1) .LSR 3) q28 = _
    rw [addShift, logicalShiftThree, advanceAt base _ 156 rfl]
    change put base 160 q28 15 (old.smoothed - (old.smoothed >>> (3 : Nat)) + (reg q16 1 >>> (3 : Nat))) = _
    rw [q16R1]
  have maskSmooth : Fetched (program base) q29 [pureAt base 160] q30 := by
    apply replayOne base q29 q30 ⟨40, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.logicalImm .W64 .AND (.gpr 12) (.gpr 12) 7) q29 = _
    rw [andImm, advanceAt base _ 160 rfl]
    rfl
  have maskAdjusted : Fetched (program base) q30 [pureAt base 164] q31 := by
    apply replayOne base q30 q31 ⟨41, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.logicalImm .W64 .AND (.gpr 1) (.gpr 1) 7) q30 = _
    rw [andImm, advanceAt base _ 164 rfl]
    change put base 168 q30 1 (reg q16 1 &&& 7) = _
    rw [q16R1]
  have compareSmoothRem : Fetched (program base) q31 [pureAt base 168] q32 := by
    apply replayOne base q31 q32 ⟨42, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 12) .LSL 0) q31 = _
    rw [compare, advanceAt base _ 168 rfl]
    rfl
  have completeSmooth : Fetched (program base) q32 [pureAt base 172] q33 := by
    apply replayOne base q32 q33 ⟨43, by decide⟩ im27 q16Run rfl rfl
    change (program base).evalInst (.addSubCarry .W64 .SUB (.gpr 15) (.gpr 15) .xzr) q32 = _
    rw [sbcZero base q32 15 (adjusted &&& 7) (old.smoothed &&& 7) rfl, advanceAt base _ 172 rfl]
    rfl

  have storeSmooth : Fetched (program base) q33 [writeAt base 176 (conn s + smoothedOffset)] q34 := by
    apply replayOne base q33 q34 ⟨44, by decide⟩ im27 q16Run rfl
    · change (q33.pc, none, some (reg q16 0 + smoothedOffset, 8)) = _
      rw [q16R0]
      rfl
    · change (program base).evalInst (.str .X64 (.gpr 15) (.Offset (.gpr 0) smoothedOffset)) q33 = _
      rw [wordStore base q33 15 0 smoothedOffset (by change m27.canWrite (reg q16 0 + smoothedOffset) 8 = true; rw [q16R0]; exact wrSmooth),
        advanceAt base _ 176 rfl]
      change jump base 180 (q33.setMem (m27.write64 (reg q16 0 + smoothedOffset) smooth)) = _
      rw [q16R0]
  have moveOK : Fetched (program base) q34 [pureAt base 180] q35 := by
    apply replayOne base q34 q35 ⟨45, by decide⟩ im34 q16Run rfl rfl
    change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) q34 = _
    rw [moveStatus, advanceAt base _ 180 rfl]
    rfl

  have returnSaved : reg q35 30 = reg s 30 := by
    by_cases h : budget.toNat < delayValue.toNat <;> cases hc : conf <;>
      simp only [q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21,
        q20, q19, q18, q17, q16, subtractTail, subtractEntry, q15, q14, q13,
        capTail, capCompare, capLoad, capEntry, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1,
        h, hc, Bool.false_eq_true, if_false, if_true] <;> rfl
  have returnStep : Fetched (program base) q35 [pureAt base 184] q36 := by
    apply replayOne base q35 q36 ⟨46, by decide⟩ im34 q16Run rfl rfl
    change q35.setPC (reg q35 30) = _
    rw [returnSaved]
  have trace0 := (fetchedJoin one (fetchedJoin two (fetchedJoin three (fetchedJoin four startLater))))
  have trace1 := (fetchedJoin loadMin (fetchedJoin compareMin (fetchedJoin chooseMin (fetchedJoin storeMin loadDelay))))
  have trace2 := (fetchedJoin loadFlags (fetchedJoin test (fetchedJoin capPath (fetchedJoin computeBudget compareBudget))))
  have trace3 := (fetchedJoin q16Path (fetchedJoin loadSmooth (fetchedJoin signedDiff (fetchedJoin absoluteDiff loadVar))))
  have trace4 := (fetchedJoin subtractVarHigh (fetchedJoin addDiffHigh (fetchedJoin maskVar (fetchedJoin maskDiff compareVarRem))))
  have trace5 := (fetchedJoin completeVar (fetchedJoin storeVar (fetchedJoin subtractSmoothHigh (fetchedJoin addAdjustedHigh maskSmooth))))
  have trace6 := (fetchedJoin maskAdjusted (fetchedJoin compareSmoothRem (fetchedJoin completeSmooth (fetchedJoin storeSmooth moveOK))))
  have trace7 := returnStep
  refine ⟨q36, ?_, ?_, ?_, ?_⟩
  · have replay := (fetchedJoin trace0 (fetchedJoin trace1 (fetchedJoin trace2 (fetchedJoin trace3 (fetchedJoin trace4 (fetchedJoin trace5 (fetchedJoin trace6 trace7)))))))
    simpa [expectedTrace, later, old, sample, low, delayValue, budget, conf, raw, maxDelay,
      pureAt, readAt, writeAt, List.append_assoc] using replay
  · rw [referenceMemory, laterEstimate _ _ _ _ _ _ later]
    change m34 = writeEstimate Memory.write64 s.mem (conn s) (decide ((before s).first = unset)) _
    simp only [later, decide_false, writeEstimate, Bool.false_eq_true, if_false, m34, m27, m9, m2, smooth, var, diff, adjusted, low, delayValue, raw, maxDelay, conf, sample, old]
  · unfold NormalReturn
    refine ⟨rfl, ?_, q16Run, ?_, ?_, ?_⟩
    · by_cases h : budget.toNat < delayValue.toNat <;> cases hc : conf <;>
        simp only [q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21,
          q20, q19, q18, q17, q16, subtractTail, subtractEntry, q15, q14, q13, capTail, capCompare,
          capLoad, capEntry, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, h, hc,
          Bool.false_eq_true, if_false, if_true] <;> rfl
    · exact regPutSelf base 184 q34 0 status (by decide)
    · intro r h0 h1 h2 h9 h10 h12 h13 h14 h15
      change r ≠ 0#5 at h0
      change r ≠ 1#5 at h1
      change r ≠ 2#5 at h2
      change r ≠ 9#5 at h9
      change r ≠ 10#5 at h10
      change r ≠ 12#5 at h12
      change r ≠ 13#5 at h13
      change r ≠ 14#5 at h14
      change r ≠ 15#5 at h15
      by_cases h : budget.toNat < delayValue.toNat <;> cases hc : conf <;>
        simp [q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21,
          q20, q19, q18, q17, q16, subtractTail, subtractEntry, q15, q14, q13, capTail, capCompare,
          capLoad, capEntry, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1,
          put, jump, setFlags, State.setPC, State.setMem, State.setPState, State.writeReg64,
          RegFile.write, RegFile.read, h, hc, h0, h1, h2, h9, h10, h12, h13, h14, h15]
    · by_cases h : budget.toNat < delayValue.toNat <;> cases hc : conf <;>
        simp only [q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21,
          q20, q19, q18, q17, q16, subtractTail, subtractEntry, q15, q14, q13, capTail, capCompare,
          capLoad, capEntry, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, h, hc,
          Bool.false_eq_true, if_false, if_true] <;> rfl
  · unfold expectedTrace
    dsimp only
    rw [if_neg later]
    split <;> split <;>
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega

theorem contract : Contract := by
  intro base s entry
  by_cases h : (before s).first = unset
  · exact initializes base s entry h
  · exact repeats base s entry h

theorem equal : Expected := by
  constructor <;> exact contract

#print axioms equal

end Quic.RTTSample.ARM64
