import Requirements.QuicCCAckedARM64
import Proofs.QuicCCAckedDivision

namespace Quic.CCAcked.ARM64

open Arm64

private def instruction (i : Fin words.length) : Instr :=
  (decode words[i.val]).getD (.ret (.gpr 30))

private theorem decoded (i : Fin words.length) :
    decode words[i.val] = some (instruction i) := by decide +revert +kernel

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
    have h : i.val < 33 := i.isLt
    exact apart (4 * i.val + j) (by change _ < 132; omega) k hk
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

private theorem compareInstruction (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPState]

private theorem branchLS (base : Word) (s : State) (a b displacement : Word)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .LS displacement) s =
      if b.toNat < a.toNat then s.advancePC else s.setPC (s.pc + displacement) := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, compareZero]
  by_cases h : b.toNat < a.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · by_cases e : a.toNat = b.toNat
    · simp [e]
    · have lt : a.toNat < b.toNat := by omega
      simp [h, e, Nat.not_le_of_gt lt]

private theorem branchCC (base : Word) (s : State) (a b displacement : Word)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .CC displacement) s =
      if a.toNat < b.toNat then s.setPC (s.pc + displacement) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.le_of_not_gt, Nat.not_le_of_gt]

private theorem moveWideInstruction (base : Word) (s : State) (d : BitVec 5) (value : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr d) value 0) s =
      (s.writeReg64 (.gpr d) (value.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

private theorem returnInstruction (base : Word) (s : State) :
    (program base).evalInst (.ret (.gpr 30)) s = s.setPC (s.readReg64 (.gpr 30)) := rfl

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

private theorem execBoot (base : Word) (s : State) (e : Entry base s) :
    let early := outsideRecovery (before s) (sent s)
    let q1 := put base 4 s 1 (sent s)
    let q2 := put base 8 q1 3 (before s).recovery
    let q3 := setFlags base 12 q2 (compareFlags (sent s) (before s).recovery)
    let q4 := jump base (if early then 16 else 116) q3
    Fetched (program base) s
      [readAt base 0 (sentPtr s), readAt base 4 (cc s + recoveryOffset),
        pureAt base 8, pureAt base 12] q4 := by
  dsimp only
  let q1 := put base 4 s 1 (sent s)
  let q2 := put base 8 q1 3 (before s).recovery
  let q3 := setFlags base 12 q2 (compareFlags (sent s) (before s).recovery)
  let q4 := jump base (if outsideRecovery (before s) (sent s) then 16 else 116) q3
  change Fetched _ s _ q4
  have h1 : Fetched (program base) s [readAt base 0 (sentPtr s)] q1 := by
    apply replayOne base s q1 ⟨0, by decide⟩ e.image e.running
    · simpa [relativeAddress] using e.pc
    · change (s.pc, some (s.readReg64 (.gpr 1) + 0, 8), none) = _
      simp [readAt, sentPtr, relativeAddress, e.pc]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
      rw [wordLoad base s 1 1 0 (by simpa [sentPtr] using e.readSent)]
      simp [q1, put, sent, sentPtr, State.advancePC, State.setPC, State.writeReg64, e.pc, relativeAddress]
  have h2 : Fetched (program base) q1 [readAt base 4 (cc s + recoveryOffset)] q2 := by
    apply replayOne base q1 q2 ⟨1, by decide⟩ (by exact e.image) (by exact e.running) (by rfl)
    · change (q1.pc, some (q1.readReg64 (.gpr 0) + 16, 8), none) = _
      rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 16)) q1 = _
      rw [wordLoad base q1 3 0 16 (by exact e.readRecovery)]
      simp [q2, q1, put, before, snapshot, cc, recoveryOffset, State.advancePC, State.setPC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write, relativeAddress, BitVec.add_assoc]
  have h3 : Fetched (program base) q2 [pureAt base 8] q3 := by
    apply replayOne base q2 q3 ⟨2, by decide⟩ (by exact e.image) (by exact e.running) (by rfl)
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0) q2 = _
      rw [compareInstruction]
      simp [q3, q2, q1, setFlags, put, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, relativeAddress, BitVec.add_assoc]
  have h4 : Fetched (program base) q3 [pureAt base 12] q4 := by
    apply replayOne base q3 q4 ⟨3, by decide⟩ (by exact e.image) (by exact e.running) (by rfl)
    · rfl
    · change (program base).evalInst (.bCond .LS 104) q3 = _
      rw [branchLS base q3 (sent s) (before s).recovery 104 rfl]
      by_cases h : outsideRecovery (before s) (sent s)
      · have h' : (before s).recovery.toNat < (sent s).toNat := h
        simpa only [if_pos h, if_pos h', q4] using advanceAt base q3 12 rfl
      · have h' : ¬ (before s).recovery.toNat < (sent s).toNat := h
        simpa only [if_neg h, if_neg h', q4] using jumpBy base q3 12 116 104 rfl (by decide)
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 h4))


private abbrev reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

private theorem regPutSelf (b : Word) (n : Nat) (s : State) (r : BitVec 5) (v : Word) (h : r ≠ 31#5) :
    reg (put b n s r v) r = v := by
  simp [put, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h]

private theorem regPutOther (b : Word) (n : Nat) (s : State) (d r : BitVec 5) (v : Word)
    (h : r ≠ d) : reg (put b n s d v) r = reg s r := by
  by_cases hd : d = 31#5 <;>
    simp [put, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h, hd]

private theorem cmpFlagsCC (a b : Word) (h : ¬ a.toNat < b.toNat) :
    (compareFlags a b).c = true := by rw [compareCarry]; simp [Nat.le_of_not_gt h]

private theorem cmpFlagsLO (a b : Word) (h : a.toNat < b.toNat) :
    (compareFlags a b).c = false := by rw [compareCarry]; simp [Nat.not_le_of_gt h]

private theorem shiftOne (v : Word) :
    evalBitfield .W64 .UBFM v v 63 62 = v <<< (1 : Nat) := rfl

private theorem decCounter (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem toNatCount (k : Nat) (bound : k < 64) :
    (BitVec.ofNat 64 k).toNat = k := by
  exact Nat.mod_eq_of_lt (by omega)

private theorem subWithCarry64 (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem immAddSub (base : Word) (s : State) (op : AddSubOp) (d : BitVec 5)
    (val : Word) (h : evalAddSub .W64 op (reg s d) 1 = (val, none)) :
    (program base).evalInst (.addSubImm .W64 op (.gpr d) (.gpr d) 1 false) s =
      (s.writeReg64 (.gpr d) val).advancePC := by
  change evalAddSub .W64 op (s.readReg64 (.gpr d)) 1#64 = (val, none) at h
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, h]

private theorem shiftVariable (base : Word) (s : State) (op : DataProc2Op) (r : BitVec 5)
    (k : Nat) (bound : k < 64) (counter : reg s 4 = BitVec.ofNat 64 k)
    (v : Word)
    (hop : (op = .LSLV ∧ v = reg s r <<< k) ∨ (op = .LSRV ∧ v = reg s r >>> k)) :
    (program base).evalInst (.dataProc2 .W64 op (.gpr 6) (.gpr r) (.gpr 4)) s =
      (s.writeReg64 (.gpr 6) v).advancePC := by
  change s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k at counter
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Program.evalInst, execInstWithSvc, execDataProc2, State.readReg, State.writeReg,
      counter, shift64, toNatCount k bound, Nat.mod_eq_of_lt bound]

private def LoopFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ ambient t = ambient s ∧
  reg t 0 = reg s 0 ∧ reg t 3 = reg s 3 ∧
  (∀ r : BitVec 5, 7 ≤ r.toNat → t.regs.read r = s.regs.read r)

private theorem LoopFrame.trans {s t u : State} (a : LoopFrame s t) (b : LoopFrame t u) :
    LoopFrame s u := by
  rcases a with ⟨am, as, aa, a0, a3, ar⟩
  rcases b with ⟨bm, bs, ba, b0, b3, br⟩
  exact ⟨bm.trans am, bs.trans as, ba.trans aa, b0.trans a0, b3.trans a3,
    fun r hr => (br r hr).trans (ar r hr)⟩

private def loopHead := [64, 68, 72, 76, 80]
private def loopSubtract := [84, 88, 92]
private def loopBack := [96]

private def divideFrame (base : Word) (s : State) (k : Nat) (q r : Word) : State :=
  let q1 := put base 68 s 4 (BitVec.ofNat 64 k)
  let q2 := put base 72 q1 5 (q <<< (1 : Nat))
  let q3 := put base 76 q2 6 (r >>> k)
  setFlags base 80 q3 (compareFlags (r >>> k) (reg s 3))

private theorem loopPrefix (base : Word) (s : State) (k : Nat) (bound : k < 64)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 64)
    (count : reg s 4 = BitVec.ofNat 64 (k + 1)) :
    Fetched (program base) s ([64, 68, 72, 76].map (pureAt base))
      (divideFrame base s k (reg s 5) (reg s 2)) := by
  let q1 := put base 68 s 4 (BitVec.ofNat 64 k)
  let q2 := put base 72 q1 5 (reg s 5 <<< (1 : Nat))
  let q3 := put base 76 q2 6 (reg s 2 >>> k)
  let q4 := divideFrame base s k (reg s 5) (reg s 2)
  have h1 : Fetched (program base) s [pureAt base 64] q1 := by
    apply replayOne base s q1 ⟨16, by decide⟩ loaded running pc
    · simp only [observe, pureAt, pc]
      rfl
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false) s = _
      rw [immAddSub base s .SUB 4 (BitVec.ofNat 64 k) (by
        rw [count, ← decCounter k]
        generalize BitVec.ofNat 64 (k + 1) = v
        simp [evalAddSub]
        change (AddWithCarry64 v (~~~(1 : Word)) true).1 = v - 1
        exact subWithCarry64 v 1)]
      simp [q1, put, State.advancePC, State.setPC, State.writeReg64, pc, relativeAddress, BitVec.add_assoc]
  have h2 : Fetched (program base) q1 [pureAt base 68] q2 := by
    apply replayOne base q1 q2 ⟨17, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 63 62) q1 = _
      simp only [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, shiftOne]
      change (q1.writeReg64 (.gpr 5) (reg q1 5 <<< (1 : Nat))).advancePC = _
      rw [show reg q1 5 = reg s 5 by apply regPutOther; decide]
      simp [q2, q1, put, State.advancePC, State.setPC, State.writeReg64, relativeAddress, BitVec.add_assoc]
  have h3 : Fetched (program base) q2 [pureAt base 72] q3 := by
    apply replayOne base q2 q3 ⟨18, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.dataProc2 .W64 .LSRV (.gpr 6) (.gpr 2) (.gpr 4)) q2 = _
      rw [shiftVariable base q2 .LSRV 2 k bound (by simp [q2, q1, regPutOther, regPutSelf ]) _ (Or.inr ⟨rfl, rfl⟩)]
      rw [show reg q2 2 = reg s 2 by simp [q2, q1, regPutOther]]
      simp [q3, q2, q1, put, State.advancePC, State.setPC, State.writeReg64, relativeAddress, BitVec.add_assoc]
  have h4 : Fetched (program base) q3 [pureAt base 76] q4 := by
    apply replayOne base q3 q4 ⟨19, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst
        (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0) q3 = _
      rw [compareInstruction]
      change (q3.setPState (compareFlags (reg q3 6) (reg q3 3))).advancePC = _
      rw [show reg q3 6 = reg s 2 >>> k by apply regPutSelf; decide, show reg q3 3 = reg s 3 by
        simp [q3, q2, q1, regPutOther]]
      simp [q4, q3, divideFrame, q2, q1, put, setFlags, State.advancePC, State.setPC,
        State.setPState, State.writeReg64, relativeAddress, BitVec.add_assoc]
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 h4))


private theorem addWithCarry64 (x y : Word) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem subInstruction (base : Word) (s : State) (d a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUB (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (reg s a - reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subWithCarry64]

private theorem branchZero (base : Word) (s : State) (r : BitVec 5) (off : Word)
    (nonzero : Bool) :
    (program base).evalInst (.cbz .W64 nonzero (.gpr r) off) s =
      if (nonzero = true ↔ reg s r ≠ 0) then s.setPC (s.pc + off) else s.advancePC := by
  cases nonzero <;> simp [Program.evalInst, execInstWithSvc, State.readReg, reg]

private theorem addImmInstruction (base : Word) (s : State) (r : BitVec 5) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr r) (.gpr r) 1 false) s =
      (s.writeReg64 (.gpr r) (reg s r + 1)).advancePC :=
  immAddSub base s .ADD r _ (by simp [evalAddSub, addWithCarry64])

private def finishDigit (base : Word) (s : State) (k : Nat) : State :=
  let r := reg s 2
  let d := reg s 3
  let q := reg s 5
  let a := divideFrame base s k q r
  let f := if d.toNat ≤ (r >>> k).toNat then
    let b := jump base 84 a
    let c := put base 88 b 6 (d <<< k)
    let e := put base 92 c 2 (r - (d <<< k))
    put base 96 e 5 ((q <<< (1 : Nat)) + 1)
  else jump base 96 a
  jump base (if k = 0 then 100 else 64) f

private theorem loopDigit (base : Word) (s : State) (k : Nat) (bound : k < 64)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 64)
    (count : reg s 4 = BitVec.ofNat 64 (k + 1)) :
    let d := reg s 3
    let r := reg s 2
    let sub := d.toNat ≤ (r >>> k).toNat
    let trace := loopHead ++ (if sub then loopSubtract else []) ++ loopBack
    Fetched (program base) s (trace.map (pureAt base)) (finishDigit base s k) := by
  dsimp only
  let d := reg s 3
  let r := reg s 2
  let q := reg s 5
  let a := divideFrame base s k q r
  let b := jump base 84 a
  let c := put base 88 b 6 (d <<< k)
  let e := put base 92 c 2 (r - (d <<< k))
  let f := put base 96 e 5 ((q <<< (1 : Nat)) + 1)
  let g := jump base 96 a
  have initial := loopPrefix base s k bound loaded running pc count
  have countA : reg a 4 = BitVec.ofNat 64 k := by
    change reg (put base 76 (put base 72 (put base 68 s 4 _) 5 _) 6 _) 4 = _
    simp [regPutOther, regPutSelf]
  have divA : reg a 3 = d := by
    change reg (put base 76 (put base 72 (put base 68 s 4 _) 5 _) 6 _) 3 = _
    simp [regPutOther, d]
  have remA : reg a 2 = r := by
    change reg (put base 76 (put base 72 (put base 68 s 4 _) 5 _) 6 _) 2 = _
    simp [regPutOther, r]
  have quoA : reg a 5 = q <<< (1 : Nat) := by
    change reg (put base 76 (put base 72 (put base 68 s 4 _) 5 _) 6 _) 5 = _
    simp [regPutOther, regPutSelf, q]
  have last (t : State) (tpc : t.pc = relativeAddress base 96)
      (tm : t.mem = s.mem) (tr : t.status = .Running)
      (tc : reg t 4 = BitVec.ofNat 64 k) :
      Fetched (program base) t [pureAt base 96] (jump base (if k = 0 then 100 else 64) t) := by
    apply replayOne base t _ ⟨24, by decide⟩ (tm ▸ loaded) tr tpc
    · simp only [pureAt, observe, tpc]
      rfl
    · change (program base).evalInst (.cbz .W64 true (.gpr 4) (-32 : Word)) t = _
      rw [branchZero, tc]
      by_cases hk : k = 0
      · subst k
        exact advanceAt base t 96 tpc
      · have nz : BitVec.ofNat 64 k ≠ 0 := by
          intro hz
          apply hk
          simpa [toNatCount k bound] using congrArg BitVec.toNat hz
        simp only [if_neg hk, true_iff, if_pos nz]
        exact jumpBy base t 96 64 (-32) tpc (by decide)
  by_cases take : (reg s 3).toNat ≤ (reg s 2 >>> k).toNat
  · have h5 : Fetched (program base) a [pureAt base 80] b := by
      apply replayOne base a b ⟨20, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.bCond .CC 16) a = _
        rw [branchCC base a (r >>> k) d 16 rfl, if_neg (Nat.not_lt_of_le take)]
        exact advanceAt base a 80 rfl
    have h6 : Fetched (program base) b [pureAt base 84] c := by
      apply replayOne base b c ⟨21, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.dataProc2 .W64 .LSLV (.gpr 6) (.gpr 3) (.gpr 4)) b = _
        rw [shiftVariable base b .LSLV 3 k bound countA _ (Or.inl ⟨rfl, by rw [show reg b 3 = d from divA]⟩)]
        simp [c, b, jump, put, State.advancePC, State.setPC, State.writeReg64,
          relativeAddress, BitVec.add_assoc]
    have h7 : Fetched (program base) c [pureAt base 88] e := by
      apply replayOne base c e ⟨22, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 2) (.gpr 2) (.gpr 6) .LSL 0) c = _
        rw [subInstruction, show reg c 2 = r by exact (regPutOther base 88 b 6 2 _ (by decide)).trans remA,
          show reg c 6 = d <<< k by apply regPutSelf; decide]
        simp [e, c, put, State.advancePC, State.setPC, State.writeReg64, relativeAddress, BitVec.add_assoc]
    have h8 : Fetched (program base) e [pureAt base 92] f := by
      apply replayOne base e f ⟨23, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 1 false) e = _
        rw [addImmInstruction, show reg e 5 = q <<< (1 : Nat) by simpa [e, c, regPutOther] using quoA]
        simp [f, e, put, State.advancePC, State.setPC, State.writeReg64, relativeAddress, BitVec.add_assoc]
    have h9 := last f rfl rfl running (by simpa [f, e, c, regPutOther] using countA)
    simp only [finishDigit, if_pos take, loopHead, loopSubtract, loopBack, List.map_append]
    have path := fetchedJoin initial (fetchedJoin h5 (fetchedJoin h6 (fetchedJoin h7 (fetchedJoin h8 h9))))
    exact path
  · have skip : (r >>> k).toNat < d.toNat := Nat.lt_of_not_ge take
    have h5 : Fetched (program base) a [pureAt base 80] g := by
      apply replayOne base a g ⟨20, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.bCond .CC 16) a = _
        rw [branchCC base a (r >>> k) d 16 rfl, if_pos skip]
        exact jumpBy base a 80 96 16 rfl (by decide)
    have h9 := last g rfl rfl running countA
    simp only [finishDigit, if_neg take, loopHead, loopBack, List.map_append, List.append_nil]
    have path := fetchedJoin initial (fetchedJoin h5 h9)
    exact path


set_option linter.unusedSimpArgs false in
private theorem digitState (base : Word) (s : State) (k : Nat) :
    let t := finishDigit base s k
    let select := (reg s 3).toNat ≤ (reg s 2 >>> k).toNat
    t.pc = relativeAddress base (if k = 0 then 100 else 64) ∧
    reg t 4 = BitVec.ofNat 64 k ∧
    reg t 2 = (if select then reg s 2 - (reg s 3 <<< k) else reg s 2) ∧
    reg t 5 = (if select then (reg s 5 <<< (1 : Nat)) + 1 else reg s 5 <<< (1 : Nat)) ∧
    LoopFrame s t := by
  dsimp only
  have visible (r : BitVec 5) (h : 7 ≤ r.toNat) :
      r ≠ 2#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> rw [eq] at h <;> contradiction
  by_cases choose : (reg s 3).toNat ≤ (reg s 2 >>> k).toNat
  all_goals
    simp only [finishDigit, choose, if_true, if_false, divideFrame]
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals try
    first
    | rfl
    | simp [put, jump, setFlags, State.writeReg64, State.setPC, State.setPState,
        State.readReg64, RegFile.read, RegFile.write]
  all_goals
    intro rr hr
    obtain ⟨h2, h4, h5, h6⟩ := visible rr hr
    simp [put, jump, setFlags, State.writeReg64, State.setPC, State.setPState,
      RegFile.read, RegFile.write, h2, h4, h5, h6]

private theorem runDivision (base : Word) (s : State) (k : Nat) (bound : k < 64)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 64)
    (count : reg s 4 = BitVec.ofNat 64 (k + 1)) :
    ∃ t, Fetched (program base) s
      ((divisionSites loopHead loopSubtract loopBack (reg s 3) (k + 1) (reg s 2)).map (pureAt base)) t ∧
      t.pc = relativeAddress base 100 ∧
      reg t 5 = divideWords (reg s 3) (k + 1) (reg s 5) (reg s 2) ∧ LoopFrame s t := by
  induction k generalizing s with
  | zero =>
    have h := loopDigit base s 0 bound loaded running pc count
    obtain ⟨hpc, _, _, hq, frame⟩ := digitState base s 0
    refine ⟨finishDigit base s 0, ?_, hpc, ?_, frame⟩
    · by_cases select : (reg s 3).toNat ≤ (reg s 2 >>> (0 : Nat)).toNat
      · simpa only [divisionSites, if_pos select, List.append_nil] using h
      · simpa only [divisionSites, if_neg select, List.append_nil] using h
    · by_cases select : (reg s 3).toNat ≤ (reg s 2 >>> (0 : Nat)).toNat
      · simpa only [divideWords, if_pos select] using hq
      · simpa only [divideWords, if_neg select] using hq
  | succ k ih =>
    let t := finishDigit base s (k + 1)
    have step := loopDigit base s (k + 1) bound loaded running pc count
    obtain ⟨hpc, hn, hr, hq, frame⟩ := digitState base s (k + 1)
    change LoopFrame s t at frame
    change reg t 2 = (if (reg s 3).toNat ≤ (reg s 2 >>> (k + 1)).toNat then
      reg s 2 - (reg s 3 <<< (k + 1)) else reg s 2) at hr
    change reg t 5 = (if (reg s 3).toNat ≤ (reg s 2 >>> (k + 1)).toNat then
      (reg s 5 <<< (1 : Nat)) + 1 else reg s 5 <<< (1 : Nat)) at hq
    obtain ⟨u, path, endPC, result, finalFrame⟩ := ih t (by omega)
      (frame.1 ▸ loaded) (frame.2.1 ▸ running) (by simpa using hpc) hn
    refine ⟨u, ?_, endPC, ?_, frame.trans finalFrame⟩
    · have total := fetchedJoin step path
      have hd : reg t 3 = reg s 3 := frame.2.2.2.2.1
      by_cases select : (reg s 3).toNat ≤ (reg s 2 >>> (k + 1)).toNat
      · simpa only [divisionSites, if_pos select, hd, hr, List.map_append, List.append_assoc]
          using total
      · simpa only [divisionSites, if_neg select, hd, hr, List.append_nil, List.map_append, List.append_assoc]
          using total
    · have hd : reg t 3 = reg s 3 := frame.2.2.2.2.1
      by_cases select : (reg s 3).toNat ≤ (reg s 2 >>> (k + 1)).toNat
      · simpa only [divideWords, if_pos select, hd, hr, hq] using result
      · simpa only [divideWords, if_neg select, hd, hr, hq] using result


private def booted (base : Word) (s : State) : State :=
  let a := put base 4 s 1 (sent s)
  let b := put base 8 a 3 (before s).recovery
  let c := setFlags base 12 b (compareFlags (sent s) (before s).recovery)
  jump base (if outsideRecovery (before s) (sent s) then 16 else 116) c

private def RegFrame (s t : State) : Prop :=
  ambient t = ambient s ∧ ∀ r : BitVec 5, 7 ≤ r.toNat → t.regs.read r = s.regs.read r

private theorem RegFrame.trans {s t u : State} (a : RegFrame s t) (b : RegFrame t u) :
    RegFrame s u :=
  ⟨b.1.trans a.1, fun r hr => (b.2 r hr).trans (a.2 r hr)⟩

private theorem putFrame (b : Word) (n : Nat) (s : State) (d : BitVec 5) (v : Word)
    (h : d.toNat < 7) : RegFrame s (put b n s d v) := by
  refine ⟨rfl, ?_⟩
  intro r hr
  have hn : r ≠ d := by
    intro eq
    rw [eq] at hr
    omega
  by_cases hd : d = 31#5 <;>
    simp [put, State.setPC, State.writeReg64, RegFile.read, RegFile.write, hd, hn]

private theorem flagsFrame (b : Word) (n : Nat) (s : State) (v : PState) :
    RegFrame s (setFlags b n s v) := ⟨rfl, fun _ _ => rfl⟩

private theorem jumpFrame (b : Word) (n : Nat) (s : State) : RegFrame s (jump b n s) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem bootFrame (base : Word) (s : State) : RegFrame s (booted base s) :=
  (putFrame base 4 s 1 (sent s) (by decide)).trans
    ((putFrame base 8 _ 3 (before s).recovery (by decide)).trans
      ((flagsFrame base 12 _ _).trans (jumpFrame base _ _)))

private theorem readPointersBoot (base : Word) (s : State) :
    cc (booted base s) = cc s ∧ sizePtr (booted base s) = sizePtr s := ⟨rfl, rfl⟩

private def returning (base : Word) (off : Nat) (s : State) (code : Word) : State :=
  (put base (off + 4) s 0 code).setPC (reg s 30)

private theorem execReturnSites (base : Word) (s : State) (off : Nat) (code : BitVec 16)
    (i j : Fin words.length)
    (mi : instruction i = .moveWide .W64 .MOVZ (.gpr 0) code 0)
    (rj : instruction j = .ret (.gpr 30))
    (off0 : 4 * i.val = off) (off1 : 4 * j.val = off + 4)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base off) :
    Fetched (program base) s [pureAt base off, pureAt base (off + 4)]
      (returning base off s (code.zeroExtend 64)) := by
  let t := put base (off + 4) s 0 (code.zeroExtend 64)
  have h1 : Fetched (program base) s [pureAt base off] t := by
    apply replayOne base s t i loaded running (by rwa [off0])
    · rw [mi]
      simp [observe, pureAt, pc]
    · rw [mi, moveWideInstruction]
      exact advanceAt base (s.writeReg64 (.gpr 0) (code.zeroExtend 64)) off pc
  have h2 : Fetched (program base) t [pureAt base (off + 4)]
      (returning base off s (code.zeroExtend 64)) := by
    apply replayOne base t _ j loaded running (by rw [off1]; rfl)
    · rw [rj]
      rfl
    · rw [rj, returnInstruction]
      rfl
  exact fetchedJoin h1 h2

private theorem execReturnOk (base : Word) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = relativeAddress base 116) :
    Fetched (program base) s [pureAt base 116, pureAt base 120] (returning base 116 s 0) :=
  execReturnSites base s 116 0 ⟨29, by decide⟩ ⟨30, by decide⟩ rfl rfl rfl rfl loaded running pc

private theorem execReturnInvalid (base : Word) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = relativeAddress base 124) :
    Fetched (program base) s [pureAt base 124, pureAt base 128]
      (returning base 124 s invalidArgument) :=
  execReturnSites base s 124 2 ⟨31, by decide⟩ ⟨32, by decide⟩ rfl rfl rfl rfl loaded running pc

private theorem returnFrame (base : Word) (off : Nat) (s : State) (code : Word) :
    RegFrame s (returning base off s code) :=
  (putFrame base (off + 4) s 0 code (by decide)).trans ⟨rfl, fun _ _ => rfl⟩

private theorem ret_normal {base off s t code} (frame : RegFrame s t)
    (live : t.status = .Running)
    (status : code = (transition (before s) (sent s) (ackedSize s)).status) :
    NormalReturn s (returning base off t code) := by
  obtain ⟨amb, regs⟩ := frame.trans (returnFrame base off t code)
  refine ⟨?_, ?_, live, ?_, regs, amb⟩
  · exact frame.2 30 (by decide)
  · have eq := congrArg State.sp amb
    exact eq
  · exact status

private def readGrowth (base : Word) (s : State) : State :=
  let a := put base 20 s 2 (ackedSize s)
  let b := put base 24 a 3 (before s).window
  let c := put base 28 b 4 (before s).threshold
  let d := setFlags base 32 c (compareFlags (before s).window (before s).threshold)
  jump base (if avoidance (before s) then 36 else 104) d

private theorem execReadGrowth (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 16)
    (sz : s.mem.canRead (sizePtr s) 8 = true)
    (w : s.mem.canRead (cc s + windowOffset) 8 = true)
    (th : s.mem.canRead (cc s + thresholdOffset) 8 = true) :
    Fetched (program base) s
      [readAt base 16 (sizePtr s), readAt base 20 (cc s + windowOffset),
        readAt base 24 (cc s + thresholdOffset), pureAt base 28, pureAt base 32]
      (readGrowth base s) := by
  let a := put base 20 s 2 (ackedSize s)
  let b := put base 24 a 3 (before s).window
  let c := put base 28 b 4 (before s).threshold
  let d := setFlags base 32 c (compareFlags (before s).window (before s).threshold)
  have h1 : Fetched (program base) s [readAt base 16 (sizePtr s)] a := by
    apply replayOne base s a ⟨4, by decide⟩ loaded running pc
    · change (s.pc, some (reg s 2 + 0, 8), none) = _
      simp [readAt, pc, sizePtr]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) s = _
      rw [wordLoad base s 2 2 0 (by simpa [sizePtr] using sz)]
      have step := advanceAt base (s.writeReg64 (.gpr 2) (ackedSize s)) 16 pc
      change (s.writeReg64 (.gpr 2) (s.mem.read64 (reg s 2 + 0#64))).advancePC = a
      simpa only [BitVec.add_zero] using step
  have h2 : Fetched (program base) a [readAt base 20 (cc s + windowOffset)] b := by
    apply replayOne base a b ⟨5, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0)) a = _
      rw [wordLoad base a 3 0 0 w]
      exact advanceAt base (a.writeReg64 (.gpr 3) (before s).window) 20 rfl
  have h3 : Fetched (program base) b [readAt base 24 (cc s + thresholdOffset)] c := by
    apply replayOne base b c ⟨6, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 8)) b = _
      rw [wordLoad base b 4 0 8 th]
      exact advanceAt base (b.writeReg64 (.gpr 4) (before s).threshold) 24 rfl
  have h4 : Fetched (program base) c [pureAt base 28] d := by
    apply replayOne base c d ⟨7, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0) c = _
      rw [compareInstruction]
      exact advanceAt base (c.setPState (compareFlags (before s).window (before s).threshold)) 28 rfl
  have h5 : Fetched (program base) d [pureAt base 32] (readGrowth base s) := by
    apply replayOne base d _ ⟨8, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.bCond .CC 72) d = _
      rw [branchCC base d (before s).window (before s).threshold 72 rfl]
      by_cases h : (before s).window.toNat < (before s).threshold.toNat
      · have mode : ¬ avoidance (before s) := fun a => Nat.not_le_of_gt h a
        simpa only [readGrowth, if_pos h, if_neg mode] using jumpBy base d 32 104 72 rfl (by decide)
      · have mode : avoidance (before s) := Nat.le_of_not_gt h
        simpa only [readGrowth, if_neg h, if_pos mode] using advanceAt base d 32 rfl
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 (fetchedJoin h4 h5)))

private theorem growthFrame (base : Word) (s : State) : RegFrame s (readGrowth base s) :=
  (putFrame base 20 s 2 (ackedSize s) (by decide)).trans
    ((putFrame base 24 _ 3 _ (by decide)).trans
      ((putFrame base 28 _ 4 _ (by decide)).trans
        ((flagsFrame base 32 _ _).trans (jumpFrame base _ _))))


private def numLow (v : Word) : Word := BitVec.ofNat 64 (datagramSize * v.toNat)

private def numHigh (v : Word) : Word :=
  ((v.zeroExtend 128 * (1200 : BitVec 128)) >>> (64 : Nat)).truncate 64

private theorem numLow_mul (v : Word) : v * 1200 = numLow v := by
  apply BitVec.eq_of_toNat_eq
  simp [numLow, datagramSize, BitVec.toNat_mul, Nat.mul_comm]

private theorem numHigh_zero (v : Word) :
    numHigh v = 0#64 ↔ datagramSize * v.toNat < limit := by
  have hword := v.isLt
  have hbound : v.toNat * 1200 < 2 ^ 128 := by omega
  have hquot : (v.toNat * 1200) / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by exact hbound)
  have hn : (numHigh v).toNat = v.toNat * 1200 / 2 ^ 64 := by
    simp only [numHigh, BitVec.truncate, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (show v.toNat < 2 ^ 128 by omega),
      show (1200 : BitVec 128).toNat = 1200 by rfl,
      Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hquot]
  constructor
  · intro h
    rw [h, BitVec.toNat_zero] at hn
    unfold datagramSize limit
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp (by omega : (v.toNat * 1200) / 2 ^ 64 < 1)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hn, BitVec.toNat_zero]
    apply Nat.div_eq_of_lt
    simpa [datagramSize, limit, Nat.mul_comm] using h

private def prepared (base : Word) (s : State) : State :=
  let sz := reg s 2
  if reg s 3#5 = 0#64 then jump base 124 s
  else
    let a := jump base 40 s
    let b := put base 44 a 4 1200
    let c := put base 48 b 5 (numHigh sz)
    if limit ≤ datagramSize * sz.toNat then jump base 124 c
    else
      let d := jump base 52 c
      let e := put base 56 d 2 (numLow sz)
      let f := put base 60 e 4 64
      put base 64 f 5 0

private def prepSites (s : State) : List Nat :=
  [36] ++ (if reg s 3#5 = 0#64 then []
    else [40, 44, 48] ++
      (if limit ≤ datagramSize * (reg s 2).toNat then [] else [52, 56, 60]))

private theorem execPrep (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 36) :
    Fetched (program base) s ((prepSites s).map (pureAt base)) (prepared base s) := by
  let sz := reg s 2
  let a := jump base 40 s
  let b := put base 44 a 4 1200
  let c := put base 48 b 5 (numHigh sz)
  let d := jump base 52 c
  let e := put base 56 d 2 (numLow sz)
  let f := put base 60 e 4 64
  let g := put base 64 f 5 0
  have h1 (zero : Bool) (hz : zero = true ↔ reg s 3#5 = 0#64) :
      Fetched (program base) s [pureAt base 36] (jump base (if zero then 124 else 40) s) := by
    apply replayOne base s _ ⟨9, by decide⟩ loaded running pc
    · simp only [observe, pureAt, pc]
      rfl
    · change (program base).evalInst (.cbz .W64 false (.gpr 3) 88) s = _
      rw [branchZero]
      change (if (false = true ↔ reg s 3#5 ≠ 0#64) then _ else _) = _
      cases zero with
      | false =>
        have h : reg s 3#5 ≠ 0#64 := fun e => Bool.false_ne_true (hz.mpr e)
        simpa [h] using advanceAt base s 36 pc
      | true =>
        have h := hz.mp rfl
        simpa [h] using jumpBy base s 36 124 88 pc (by decide)
  by_cases zero : reg s 3#5 = 0#64
  · simpa [prepSites, prepared, zero] using h1 true (by simp [zero])
  · have h1' : Fetched (program base) s [pureAt base 36] a := h1 false (by simp [zero])
    have h2 : Fetched (program base) a [pureAt base 40] b := by
      apply replayOne base a b ⟨10, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 1200 0) a = _
        rw [moveWideInstruction]
        exact advanceAt base (a.writeReg64 (.gpr 4) 1200) 40 rfl
    have h3 : Fetched (program base) b [pureAt base 44] c := by
      apply replayOne base b c ⟨11, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.dataProc3 .W64 .UMULH (.gpr 5) (.gpr 2) (.gpr 4) .xzr) b = _
        change (b.writeReg64 (.gpr 5) (numHigh sz)).advancePC = _
        exact advanceAt base (b.writeReg64 (.gpr 5) (numHigh sz)) 44 rfl
    have h4 : Fetched (program base) c [pureAt base 48]
        (jump base (if limit ≤ datagramSize * (reg s 2).toNat then 124 else 52) c) := by
      apply replayOne base c _ ⟨12, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.cbz .W64 true (.gpr 5) 76) c = _
        rw [branchZero, show reg c 5 = numHigh sz by rfl]
        simp only [true_iff]
        have zeroHigh := numHigh_zero sz
        by_cases high : limit ≤ datagramSize * (reg s 2).toNat
        · have nz : numHigh sz ≠ 0 := fun h => Nat.not_lt_of_ge high (zeroHigh.mp h)
          simpa only [if_pos nz, if_pos high] using jumpBy base c 48 124 76 rfl (by decide)
        · have z : numHigh sz = 0#64 := zeroHigh.mpr (Nat.lt_of_not_ge high)
          simpa only [if_neg high, z, not_true_eq_false, if_false] using advanceAt base c 48 rfl
    by_cases high : limit ≤ datagramSize * (reg s 2).toNat
    · have path := fetchedJoin h1' (fetchedJoin h2 (fetchedJoin h3 h4))
      simpa only [prepSites, prepared, if_neg zero, if_pos high, List.append_nil, List.map_append] using path
    · have h4' : Fetched (program base) c [pureAt base 48] d := by simpa only [if_neg high] using h4
      have h5 : Fetched (program base) d [pureAt base 52] e := by
        apply replayOne base d e ⟨13, by decide⟩ loaded running rfl
        · rfl
        · change (program base).evalInst (.dataProc3 .W64 .MADD (.gpr 2) (.gpr 2) (.gpr 4) .xzr) d = _
          change (d.writeReg64 (.gpr 2) (0#64 + sz * 1200)).advancePC = _
          rw [BitVec.zero_add, numLow_mul]
          exact advanceAt base (d.writeReg64 (.gpr 2) (numLow sz)) 52 rfl
      have h6 : Fetched (program base) e [pureAt base 56] f := by
        apply replayOne base e f ⟨14, by decide⟩ loaded running rfl
        · rfl
        · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 64 0) e = _
          rw [moveWideInstruction]
          exact advanceAt base (e.writeReg64 (.gpr 4) 64) 56 rfl
      have h7 : Fetched (program base) f [pureAt base 60] g := by
        apply replayOne base f g ⟨15, by decide⟩ loaded running rfl
        · rfl
        · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 5) 0 0) f = _
          rw [moveWideInstruction]
          exact advanceAt base (f.writeReg64 (.gpr 5) 0) 60 rfl
      have path := fetchedJoin h1' (fetchedJoin h2 (fetchedJoin h3 (fetchedJoin h4'
        (fetchedJoin h5 (fetchedJoin h6 h7)))))
      simpa only [prepSites, prepared, if_neg zero, if_neg high, List.map_append] using path

private theorem prepFrame (base : Word) (s : State) :
    LoopFrame s (prepared base s) := by
  by_cases zero : reg s 3#5 = 0#64
  · simp only [prepared, if_pos zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  by_cases high : limit ≤ datagramSize * (reg s 2).toNat
  · simp only [prepared, if_neg zero, if_pos high]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    have enter := (putFrame base 44 (jump base 40 s) 4 1200 (by decide)).trans
      (putFrame base 48 _ 5 (numHigh (reg s 2)) (by decide))
    exact (enter.trans (jumpFrame base 124 _)).2
  · simp only [prepared, if_neg zero, if_neg high]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    have enter := (putFrame base 44 (jump base 40 s) 4 1200 (by decide)).trans
      (putFrame base 48 _ 5 (numHigh (reg s 2)) (by decide))
    let source := put base 48 (put base 44 (jump base 40 s) 4 1200) 5 (numHigh (reg s 2))
    have prepare := (jumpFrame base 52 source).trans
      ((putFrame base 56 _ 2 (numLow (reg s 2)) (by decide)).trans
        ((putFrame base 60 _ 4 64 (by decide)).trans (putFrame base 64 _ 5 0 (by decide))))
    exact (enter.trans prepare).2


set_option linter.unusedSimpArgs false in
private theorem movGrowth (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 100) :
    Fetched (program base) s [pureAt base 100] (put base 104 s 2 (reg s 5)) := by
  apply replayOne base s _ ⟨25, by decide⟩ loaded running pc
  · simp only [observe, pureAt, pc]
    rfl
  · change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 5) .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
      shift64, State.readReg, State.writeReg, State.readReg64, BitVec.shiftLeft_zero, BitVec.zero_or]
    change (s.writeReg64 (.gpr 2) (reg s 5)).advancePC = _
    exact advanceAt base (s.writeReg64 (.gpr 2) (reg s 5)) 100 pc

private def overSum (a b : Word) : Prop := limit ≤ a.toNat + b.toNat
instance (a b : Word) : Decidable (overSum a b) :=
  inferInstanceAs (Decidable (limit ≤ a.toNat + b.toNat))

private theorem addCarry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide (overSum a b) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have hA := a.isLt
  have hB := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  rfl

private def added (base : Word) (s : State) : State :=
  let a := put base 108 s 3 (reg s 3 + reg s 2)
  setFlags base 108 a (AddWithCarry64 (reg s 3) (reg s 2) false).2

private theorem addsInstruction (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 2) .LSL 0) s =
      (s.writeReg64 (.gpr 3) (reg s 3 + reg s 2)
        |>.setPState (AddWithCarry64 (reg s 3) (reg s 2) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addWithCarry64]

private theorem branchOverflow (base : Word) (s : State) (a b : Word)
    (h : s.pstate = (AddWithCarry64 a b false).2) :
    (program base).evalInst (.bCond .CS 16) s =
      if overSum a b then s.setPC (s.pc + 16) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, h, addCarry]

private def stored (base : Word) (s : State) : State :=
  let q := jump base 112 (added base s)
  (q.setMem (s.mem.write64 (cc s + windowOffset) (reg s 3 + reg s 2))).setPC
    (relativeAddress base 116)

private def commitState (base : Word) (s : State) : State :=
  if overSum (reg s 3) (reg s 2) then jump base 124 (added base s)
  else stored base s

private def commitTrace (base : Word) (s : State) : List TraceEvent :=
  [pureAt base 104, pureAt base 108] ++
    (if overSum (reg s 3) (reg s 2) then [] else [writeAt base 112 (cc s + windowOffset)])

private theorem execCommit (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base 104)
    (writable : s.mem.canWrite (cc s + windowOffset) 8 = true) :
    Fetched (program base) s (commitTrace base s) (commitState base s) := by
  let a := added base s
  have first : Fetched (program base) s [pureAt base 104] a := by
    apply replayOne base s a ⟨26, by decide⟩ loaded running pc
    · simp only [observe, pureAt, pc]
      rfl
    · change (program base).evalInst
        (.addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 2) .LSL 0) s = _
      rw [addsInstruction]
      exact advanceAt base ((s.writeReg64 (.gpr 3) (reg s 3 + reg s 2)).setPState
        (AddWithCarry64 (reg s 3) (reg s 2) false).2) 104 pc
  have second : Fetched (program base) a [pureAt base 108]
      (jump base (if overSum (reg s 3) (reg s 2) then 124 else 112) a) := by
    apply replayOne base a _ ⟨27, by decide⟩ loaded running rfl
    · rfl
    · change (program base).evalInst (.bCond .CS 16) a = _
      rw [branchOverflow base a (reg s 3) (reg s 2) rfl]
      by_cases over : overSum (reg s 3) (reg s 2)
      · simpa only [if_pos over] using jumpBy base a 108 124 16 rfl (by decide)
      · simpa only [if_neg over] using advanceAt base a 108 rfl
  by_cases over : overSum (reg s 3) (reg s 2)
  · simpa only [commitState, commitTrace, if_pos over, List.append_nil] using fetchedJoin first second
  · let q := jump base 112 a
    have second' : Fetched (program base) a [pureAt base 108] q := by simpa only [if_neg over] using second
    have third : Fetched (program base) q [writeAt base 112 (cc s + windowOffset)] (stored base s) := by
      apply replayOne base q _ ⟨28, by decide⟩ loaded running rfl
      · rfl
      · change (program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 0) 0)) q = _
        rw [wordStore base q 3 0 0 writable]
        exact advanceAt base (q.setMem (s.mem.write64 (cc s + windowOffset)
          (reg s 3 + reg s 2))) 112 rfl
    simpa only [commitState, commitTrace, if_neg over] using fetchedJoin first (fetchedJoin second' third)

private theorem commitFrame (base : Word) (s : State) : RegFrame s (commitState base s) := by
  have first := (putFrame base 108 s 3 (reg s 3 + reg s 2) (by decide)).trans
    (flagsFrame base 108 _ (AddWithCarry64 (reg s 3) (reg s 2) false).2)
  change RegFrame s (added base s) at first
  by_cases over : overSum (reg s 3) (reg s 2)
  · simp only [commitState, if_pos over]
    exact first.trans (jumpFrame base 124 _)
  · simp only [commitState, if_neg over]
    exact first.trans ⟨rfl, fun _ _ => rfl⟩

private theorem commitRunning (base : Word) (s : State) :
    (commitState base s).status = s.status := by
  by_cases h : overSum (reg s 3) (reg s 2) <;> simp only [commitState, h, if_false, if_true] <;> rfl

private theorem writeKeepsImage (base : Word) (s : State) (e : Entry base s) (value : Word) :
    HasImage base (s.mem.write64 (cc s + windowOffset) value) := by
  apply stableImage base (cc s + windowOffset) s.mem value e.image
  intro i hi j hj eq
  apply e.separateCode j (by change j < 24; omega) i hi
  change base + BitVec.ofNat 64 i = cc s + 0#64 + BitVec.ofNat 64 j at eq
  simpa only [BitVec.add_zero] using eq.symm


private def endTrace (base : Word) (s : State) : List TraceEvent :=
  [pureAt base 104, pureAt base 108] ++
    (if updatesWindow (before s) (sent s) (ackedSize s) then
      [writeAt base 112 (cc s + windowOffset)] ++ [pureAt base 116, pureAt base 120]
    else [pureAt base 124, pureAt base 128])

private theorem finishArithmetic (base : Word) (s t : State) (e : Entry base s) (g : Word)
    (epoch : outsideRecovery (before s) (sent s))
    (arith : ¬ (avoidance (before s) ∧ ((before s).window = 0 ∨
      limit ≤ datagramSize * (ackedSize s).toNat)))
    (gain : g.toNat = (if avoidance (before s) then
      datagramSize * (ackedSize s).toNat / (before s).window.toNat else (ackedSize s).toNat))
    (pc : t.pc = relativeAddress base 104)
    (live : t.status = .Running)
    (memory : t.mem = s.mem) (ccEq : cc t = cc s)
    (wreg : reg t 3 = (before s).window) (greg : reg t 2 = g)
    (frame : RegFrame s t) :
    ∃ u, Fetched (program base) t (endTrace base s) u ∧ u.mem = referenceMemory s ∧ NormalReturn s u := by
  let endState := commitState base t
  have commit := execCommit base t (memory ▸ e.image) live pc (by rw [memory, ccEq]; exact e.writeWindow)
  have finalFrame := frame.trans (commitFrame base t)
  have finalLive : endState.status = .Running := (commitRunning base t).trans live
  obtain ⟨status, update⟩ := afterChecks (before s) (sent s) (ackedSize s) g epoch arith gain
  by_cases fits : (before s).window.toNat + g.toNat < limit
  · have noOver : ¬ overSum (reg t 3) (reg t 2) := by rw [overSum, wreg, greg]; exact Nat.not_le_of_gt fits
    have updateTrue : updatesWindow (before s) (sent s) (ackedSize s) = true := by
      simpa only [decide_eq_true_eq] using update.trans (decide_eq_true fits)
    simp only [if_pos fits] at status
    have memEnd : endState.mem = s.mem.write64 (cc s + windowOffset) ((before s).window + g) := by
      change (commitState base t).mem = _
      simp only [commitState, if_neg noOver]
      change t.mem.write64 (cc t + windowOffset) (reg t 3 + reg t 2) = _
      rw [memory, ccEq, wreg, greg]
    have pcEnd : endState.pc = relativeAddress base 116 := by
      change (commitState base t).pc = _
      simp only [commitState, if_neg noOver]
      rfl
    let u := returning base 116 endState 0
    have path := fetchedJoin commit
      (execReturnOk base endState (memEnd ▸ writeKeepsImage base s e _) finalLive pcEnd)
    refine ⟨u, ?_, ?_, ret_normal finalFrame finalLive (congrArg Result.status status).symm⟩
    · simpa only [commitTrace, if_neg noOver, endTrace, updateTrue, ccEq, ite_true, List.append_assoc]
        using path
    · change endState.mem = _
      rw [memEnd, referenceMemory, updateTrue, status]
      rfl
  · have over : overSum (reg t 3) (reg t 2) := by rw [overSum, wreg, greg]; exact Nat.le_of_not_gt fits
    have updateFalse : updatesWindow (before s) (sent s) (ackedSize s) = false :=
      update.trans (decide_eq_false fits)
    simp only [if_neg fits] at status
    have memEnd : endState.mem = s.mem := by
      change (commitState base t).mem = _
      simp only [commitState, if_pos over]
      exact memory
    have pcEnd : endState.pc = relativeAddress base 124 := by
      change (commitState base t).pc = _
      simp only [commitState, if_pos over]
      rfl
    let u := returning base 124 endState invalidArgument
    have path := fetchedJoin commit (execReturnInvalid base endState (memEnd ▸ e.image) finalLive pcEnd)
    refine ⟨u, ?_, ?_, ret_normal finalFrame finalLive (congrArg Result.status status).symm⟩
    · simpa only [commitTrace, if_pos over, endTrace, updateFalse, List.append_nil, ite_false] using path
    · change endState.mem = _
      rw [memEnd, referenceMemory, updateFalse]
      rfl

private theorem expectedTraceBound (base : Word) (s : State) : (expectedTrace base s).length ≤ 640 := by
  have divBound := divisionSites_bound [64, 68, 72, 76, 80] [84, 88, 92] [96]
    (before s).window 64 (numLow (ackedSize s))
  change (divisionSites _ _ _ _ _ _).length ≤ 576 at divBound
  dsimp only [numLow] at divBound
  unfold expectedTrace
  dsimp only
  repeat' first
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    | omega

private theorem armContract : Contract := by
  intro base s e
  have bound := expectedTraceBound base s
  let boot := booted base s
  have bootPath : Fetched (program base) s
      [readAt base 0 (sentPtr s), readAt base 4 (cc s + recoveryOffset), pureAt base 8, pureAt base 12] boot :=
    execBoot base s e
  by_cases epoch : outsideRecovery (before s) (sent s)
  · have bootPc : boot.pc = relativeAddress base 16 := by
      change (booted base s).pc = _
      simp only [booted, if_pos epoch]
      rfl
    let inputs := readGrowth base boot
    have loadPath := execReadGrowth base boot e.image e.running bootPc e.readSize e.readWindow e.readThreshold
    have headPath := fetchedJoin bootPath loadPath
    have frame := (bootFrame base s).trans (growthFrame base boot)
    have wf : reg inputs 3 = (before s).window := rfl
    have gf : reg inputs 2 = ackedSize s := rfl
    have cf : cc inputs = cc s := rfl
    by_cases avoid : avoidance (before s)
    · have ip : inputs.pc = relativeAddress base 36 := by
        change (readGrowth base boot).pc = _
        have h : avoidance (before boot) := avoid
        simp only [readGrowth, if_pos h]
        rfl
      let prep := prepared base inputs
      have pop := execPrep base inputs e.image e.running ip
      have pf := prepFrame base inputs
      have path := fetchedJoin headPath pop
      have prepMem : prep.mem = s.mem := pf.1
      have prepLive : prep.status = .Running := pf.2.1.trans e.running
      have prepFrame' : RegFrame s prep := frame.trans ⟨pf.2.2.1, pf.2.2.2.2.2⟩
      have prepC : cc prep = cc s := pf.2.2.2.1.trans cf
      have prepW : reg prep 3 = (before s).window := pf.2.2.2.2.1.trans wf
      by_cases zero : (before s).window = 0
      · have z' : reg inputs 3#5 = 0#64 := wf.trans zero
        have prepPc : prep.pc = relativeAddress base 124 := by
          change (prepared base inputs).pc = _
          simp only [prepared, if_pos z']
          rfl
        let u := returning base 124 prep invalidArgument
        obtain ⟨ref, update⟩ := invalidPrep (before s) (sent s) (ackedSize s) epoch avoid (.inl zero)
        have total := fetchedJoin path (execReturnInvalid base prep (prepMem ▸ e.image) prepLive prepPc)
        refine ⟨u, ?_, ?_, ret_normal prepFrame' prepLive (congrArg Result.status ref).symm, bound⟩
        · simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_pos zero, prepSites, if_pos z',
            List.append_nil, List.map_cons, List.map_nil, List.append_assoc, readAt, pureAt, sizePtr, cc]
            using total
        · change prep.mem = _
          simp only [referenceMemory, update]
          exact prepMem
      · by_cases high : limit ≤ datagramSize * (ackedSize s).toNat
        · have z' : reg inputs 3#5 ≠ 0#64 := fun h => zero (wf.symm.trans h)
          have high' : limit ≤ datagramSize * (reg inputs 2).toNat := by rwa [gf]
          have prepPc : prep.pc = relativeAddress base 124 := by
            change (prepared base inputs).pc = _
            simp only [prepared, if_neg z', if_pos high']
            rfl
          let u := returning base 124 prep invalidArgument
          obtain ⟨ref, update⟩ := invalidPrep (before s) (sent s) (ackedSize s) epoch avoid (.inr high)
          have total := fetchedJoin path (execReturnInvalid base prep (prepMem ▸ e.image) prepLive prepPc)
          refine ⟨u, ?_, ?_, ret_normal prepFrame' prepLive (congrArg Result.status ref).symm, bound⟩
          · simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_pos high,
              prepSites, if_neg z', if_pos high', List.append_nil, List.map_cons, List.map_nil,
              List.append_assoc, readAt, pureAt, sizePtr, cc] using total
          · change prep.mem = _
            simp only [referenceMemory, update]
            exact prepMem
        · have z' : reg inputs 3#5 ≠ 0#64 := fun h => zero (wf.symm.trans h)
          have high' : ¬ limit ≤ datagramSize * (reg inputs 2).toNat := by rwa [gf]
          have prepPc : prep.pc = relativeAddress base 64 := by
            change (prepared base inputs).pc = _
            simp only [prepared, if_neg z', if_neg high']
            rfl
          have prepCount : reg prep 4 = BitVec.ofNat 64 (63 + 1) := by
            change reg (prepared base inputs) 4 = _
            simp only [prepared, if_neg z', if_neg high']
            rfl
          have prepQ : reg prep 5 = 0 := by
            change reg (prepared base inputs) 5 = _
            simp only [prepared, if_neg z', if_neg high']
            rfl
          have prepN : reg prep 2 = numLow (ackedSize s) := by
            change reg (prepared base inputs) 2 = _
            simp only [prepared, if_neg z', if_neg high']
            exact congrArg numLow gf
          obtain ⟨t0, division, tpc, quotient, tFrame⟩ := runDivision base prep 63 (by decide)
            (prepMem ▸ e.image) prepLive prepPc prepCount
          let t := put base 104 t0 2 (reg t0 5)
          have tmem := tFrame.1.trans prepMem
          have tlive := tFrame.2.1.trans prepLive
          have cct := tFrame.2.2.2.1.trans prepC
          have wt := tFrame.2.2.2.2.1.trans prepW
          let growth := divideWords (before s).window 64 0 (numLow (ackedSize s))
          have gt : reg t 2 = growth := by
            change reg t0 5 = _
            rw [quotient, prepW, prepQ, prepN]
          have valid : ¬ (avoidance (before s) ∧ ((before s).window = 0 ∨
              limit ≤ datagramSize * (ackedSize s).toNat)) := by
            intro h
            exact h.2.elim zero high
          have gn : growth.toNat = (if avoidance (before s) then
              datagramSize * (ackedSize s).toNat / (before s).window.toNat else (ackedSize s).toNat) := by
            rw [if_pos avoid]
            exact machineQuotient_toNat _ _ zero (Nat.lt_of_not_ge high)
          have mv := movGrowth base t0 (tmem ▸ e.image) tlive tpc
          have f := prepFrame'.trans ((show RegFrame prep t0 from ⟨tFrame.2.2.1, tFrame.2.2.2.2.2⟩).trans
            (putFrame base 104 t0 2 (reg t0 5) (by decide)))
          obtain ⟨u, final, mem, normal⟩ :=
            finishArithmetic base s t e growth epoch valid gn rfl tlive tmem cct wt gt f
          have total := fetchedJoin path
            (fetchedJoin division (fetchedJoin mv final))
          refine ⟨u, ?_, mem, normal, bound⟩
          simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_neg high, prepSites,
            if_neg z', if_neg high', prepW, prepN, endTrace, loopHead, loopSubtract, loopBack,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            readAt, writeAt, pureAt, cc, sizePtr, numLow] using total
    · have ip : inputs.pc = relativeAddress base 104 := by
        change (readGrowth base boot).pc = _
        have h : ¬ avoidance (before boot) := avoid
        simp only [readGrowth, if_neg h]
        rfl
      obtain ⟨u, tail, mem, normal⟩ := finishArithmetic base s inputs e (ackedSize s) epoch
        (fun h => avoid h.1) (by simp [avoid]) ip e.running rfl cf wf gf frame
      have total := fetchedJoin headPath tail
      refine ⟨u, ?_, mem, normal, bound⟩
      simpa only [expectedTrace, if_pos epoch, if_neg avoid, endTrace, List.append_assoc,
        readAt, writeAt, pureAt, cc, sizePtr] using total
  · have bootPc : boot.pc = relativeAddress base 116 := by
      change (booted base s).pc = _
      simp only [booted, if_neg epoch]
      rfl
    let u := returning base 116 boot 0
    obtain ⟨ref, update⟩ := noReaction (before s) (sent s) (ackedSize s) epoch
    have total := fetchedJoin bootPath (execReturnOk base boot e.image e.running bootPc)
    refine ⟨u, ?_, ?_, ret_normal (bootFrame base s) e.running (congrArg Result.status ref).symm, bound⟩
    · simpa only [expectedTrace, if_neg epoch, readAt, pureAt] using total
    · simp only [referenceMemory, update]
      rfl

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact armContract

#print axioms quic_cc_acked.equal

end Quic.CCAcked.ARM64
