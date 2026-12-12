import Expected.QuicAppendInLeafARM64
import Std.Tactic.BVDecide

namespace Quic.AppendIn.Leaf.ARM64

open Arm64 Quic.Baseline
abbrev CPU := Arm64.State

def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 3) (.Offset (g 0) 0),
   .ldr .W64 .X64 false (g 4) (.Offset (g 2) 0),
   .moveWide .W64 .MOVZ (g 5) 7440 0,
   .addSubShift .W64 .SUBS (g 5) (g 5) (g 3) .LSL 0,
   .bCond .CC 56,
   .addSubShift .W64 .SUBS .xzr (g 5) (g 4) .LSL 0,
   .bCond .CC 48,
   .addSubShift .W64 .ADD (g 6) (g 3) (g 4) .LSL 0,
   .addSubImm .W64 .ADD (g 5) (g 0) 8 false,
   .addSubShift .W64 .ADD (g 5) (g 5) (g 3) .LSL 0,
   .cbz .W64 false (g 4) 20,
   .ldr .W32 .B8 false (g 7) (.PostIndex (g 1) 1),
   .str .B8 (g 7) (.PostIndex (g 5) 1),
   .addSubImm .W64 .SUBS (g 4) (g 4) 1 false,
   .bCond .NE (-12),
   .str .X64 (g 6) (.Offset (g 0) 0),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 0) 1 0,
   .ret (g 30)]

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchImage (h : Image base m) (i : Fin words.length) :
    (program base).fetchMem m (site base i.val) = some instructions[i.val] := by
  obtain ⟨aligned, executable, word⟩ := h i
  have atSite := congrArg (fun xs : List (Option Instr) => xs[i.val]?) decodeImage
  dsimp only at atSite
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
  have parsed := Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, parsed]
  rfl

theorem deterministic (a : Steps base resume s xs t) (b : Steps base resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached _ =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | step h => exact (h reached).elim
  | step h _ fetch _ ih =>
    cases b with
    | returned _ reached _ => exact (h reached).elim
    | step _ _ fetch' rest =>
      cases Option.some.inj (fetch.symm.trans fetch')
      rcases ih rest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : Image base m)
    (apart : ∀ j, j < 80 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : Image base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc :=  base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 20 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec pc 4 = true ∧
    (m.write8 pointer byte).read32 pc = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte store preserves every instruction word when its
destination is separated from all 80 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : Image base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 80 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : Image base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded




def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

theorem subCarry (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)




inductive Segment (base resume : Word) : CPU → List Access → CPU → Prop where
  | atEnd (s : CPU) : Segment base resume s [] s
  | advance {s t : CPU} {i : Instr} {rest : List Access} :
      s.pc ≠ resume → s.status = .Running →
      (program base).fetchMem s.mem s.pc = some i →
      Segment base resume ((program base).evalInst i s) rest t →
      Segment base resume s (observe i s :: rest) t

theorem Segment.appendTo (a : Segment base resume s es t) (b : Steps base resume t fs u) :
    Steps base resume s (es ++ fs) u := by
  induction a with
  | atEnd => exact b
  | advance away run fetch _ ih => exact .step away run fetch (ih b)

theorem Segment.join (a : Segment base resume s es t) (b : Segment base resume t fs u) :
    Segment base resume s (es ++ fs) u := by
  induction a with
  | atEnd => exact b
  | advance away run fetch _ ih => exact .advance away run fetch (ih b)

private theorem advance (i : Fin words.length) (pc : s.pc = site base i.val)
    (away : site base i.val ≠ resume) (live : s.status = .Running) (loaded : Image base s.mem)
    (executed : (program base).evalInst instructions[i.val] s = next)
    (observed : observe instructions[i.val] s = e)
    (tail : Segment base resume next es t) :
    Segment base resume s (e :: es) t := by
  have fetched := fetchImage loaded i
  rw [← pc] at fetched
  rw [← observed]
  apply Segment.advance (pc ▸ away) live fetched
  rwa [executed]

private theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  change decide ((AddWithCarry64 a (~~~b) true).1 = 0) = _
  rw [subCarry]
  congr 1
  apply propext
  constructor <;> intro h <;> bv_omega

private theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site atOffset
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

def plain (base : Word) (i : Nat) : Access := ⟨site base i, 4, none, none⟩
def readEvent (base : Word) (i : Nat) (a : Word) (w : Nat) : Access :=
  ⟨site base i, 4, some (a,w), none⟩
def writeEvent (base : Word) (i : Nat) (a : Word) (w : Nat) : Access :=
  ⟨site base i, 4, none, some (a,w)⟩

def byteTrace (base src dst : Word) : List Access :=
  [readEvent base 11 src 1, writeEvent base 12 dst 1, plain base 13, plain base 14]

def afterByte (base : Word) (s : CPU) : CPU :=
  let byte := s.mem.read8 (reg s 1)
  let loaded := (s.writeReg64 (g 1) (reg s 1 + 1)).writeReg64 (g 7) (byte.zeroExtend 64)
  let stored := (loaded.setMem (s.mem.write8 (reg s 5) byte)).writeReg64 (g 5) (reg s 5 + 1)
  let counted := (stored.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)
  counted.setPC (site base (if reg s 4 = 1 then 15 else 11))

theorem byteStep
    (pc : s.pc = site base 11)
    (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (reg s 1) 1 = true) (write : s.mem.canWrite (reg s 5) 1 = true)
    (apart : ∀ j < 80, reg s 5 ≠ atOffset base j) :
    Segment base resume s (byteTrace base (reg s 1) (reg s 5)) (afterByte base s) := by
  let byte := s.mem.read8 (reg s 1)
  let a := ((s.writeReg64 (g 1) (reg s 1 + 1)).writeReg64 (g 7) (byte.zeroExtend 64)).setPC (site base 12)
  let b := ((a.setMem (s.mem.write8 (reg s 5) byte)).writeReg64 (g 5) (reg s 5 + 1)).setPC (site base 13)
  let c := ((b.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)).setPC (site base 14)
  have readReg : s.mem.canRead (s.regs.read 1#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 5#5) 1 = true := write
  have load : (program base).evalInst instructions[11] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, readReg, byte, a,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, pc, pcAdvance]
  have store : (program base).evalInst instructions[12] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, writeReg, byte, a, b,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, pcAdvance]
  have subOne (x : Word) :
      (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := subCarry x 1
  have decrease : (program base).evalInst instructions[13] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, subOne, evalAddSub, State.readReg,
      a, b, c, compareFlags, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 14 + (-12#64) = site base 11 := by
    change base + 56#64 + (-12#64) = base + 44#64
    bv_omega
  have branch : (program base).evalInst instructions[14] c = afterByte base s := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, c, afterByte, b, a,
      State.setPC, State.setPState, State.writeReg64, State.advancePC, State.setMem,
      byte, compareZero, pcAdvance]
    by_cases last : reg s 4#5 = 1#64
    · rw [if_pos last, if_pos last]
    · rw [if_neg last, if_neg last]
      have target : site base 14 + 18446744073709551604#64 = site base 11 := jump
      rw [target]
  have imgAfter : Image base b.mem := preserveImage img apart byte
  unfold byteTrace
  apply advance ⟨11, by decide⟩ pc (away 11 (by decide)) live img load ?_
  · apply advance (s := a) ⟨12, by decide⟩ rfl (away 12 (by decide)) live img store ?_
    · apply advance (s := b) ⟨13, by decide⟩ rfl (away 13 (by decide)) live imgAfter decrease rfl
      apply advance (s := c) ⟨14, by decide⟩ rfl (away 14 (by decide)) live imgAfter branch rfl
      exact .atEnd _
    · simp [observe, instructions, evalAddrMode, a, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, writeEvent]
  · simp [observe, instructions, evalAddrMode, pc, readEvent]

section Head
set_option linter.unusedSimpArgs false

private theorem loadWord (p : Program) (s : CPU) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

private theorem addWord (p : Program) (s : CPU) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) + s.readReg64 (.gpr b))).advancePC := by
  have addResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult]

private theorem nextSite (base : Word) (index : Nat) (s : CPU)
    (current : s.pc = site base index) :
    s.advancePC = s.setPC (site base (index + 1)) := by
  simp [State.advancePC, State.setPC, site, atOffset, current, Nat.mul_succ, BitVec.ofNat_add,
    BitVec.add_assoc]

private theorem compareReg (base : Word) (s : CPU) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compareFlags]

private theorem condBranch (base : Word) (s : CPU) (i j : Nat) (off : Word) (cond : CondCode)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond cond off) s =
      s.setPC (site base (if ConditionHolds cond s.pstate then j else i + 1)) := by
  cases flag : ConditionHolds cond s.pstate
  · simp [Program.evalInst, execInstWithSvc, flag, nextSite base i s pc]
  · simp [Program.evalInst, execInstWithSvc, flag, pc, site, atOffset, BitVec.add_assoc, target]

private theorem condLT (a b : Word) : ConditionHolds .CC (compareFlags a b) = decide (a < b) := by
  simp only [ConditionHolds, compareCarry, BitVec.lt_def]
  by_cases h : a.toNat < b.toNat
  · have ge : ¬ b.toNat ≤ a.toNat := by omega
    simp [h, ge]
  · have ge : b.toNat ≤ a.toNat := by omega
    simp [h, ge]

private theorem subWord (p : Program) (s : CPU) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUBS (g d) (g a) (g b) .LSL 0) s =
      ((s.setPState (compareFlags (reg s a) (reg s b))).writeReg64 (g d)
        (reg s a - reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, compareFlags, subCarry]

private theorem movWord (p : Program) (s : CPU) (d : BitVec 5) (v : BitVec 16) :
    p.evalInst (.moveWide .W64 .MOVZ (g d) v 0) s = (s.writeReg64 (g d) (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, State.writeReg64]

def usedWord (s : CPU) : Word := s.mem.read64 (reg s 0)
def countWord (s : CPU) : Word := s.mem.read64 (reg s 2)

def afterHeaders (base : Word) (s : CPU) : CPU :=
  let u := usedWord s
  let n := countWord s
  let r := ((s.writeReg64 (g 3) u).writeReg64 (g 4) n).writeReg64 (g 5) (7440 - u)
  (r.setPState (compareFlags 7440 u)).setPC (site base 4)

def headersTrace (base : Word) (s : CPU) : List Access :=
  [readEvent base 0 (reg s 0) 8, readEvent base 1 (reg s 2) 8, plain base 2, plain base 3]

theorem readHeaders
    (pc : s.pc = site base 0) (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (usedRead : s.mem.canRead (reg s 0) 8 = true)
    (countRead : s.mem.canRead (reg s 2) 8 = true) :
    Segment base resume s (headersTrace base s) (afterHeaders base s) := by
  let a := (s.writeReg64 (g 3) (usedWord s)).setPC (site base 1)
  let b := (a.writeReg64 (g 4) (countWord s)).setPC (site base 2)
  let c := (b.writeReg64 (g 5) 7440).setPC (site base 3)
  have permit₀ : s.mem.canRead (reg s 0 + 0) 8 = true := by simpa using usedRead
  have permit₁ : a.mem.canRead (reg a 2 + 0) 8 = true := by simpa using countRead
  have op₀ : (program base).evalInst instructions[0] s = a := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 3) (.Offset (g 0) 0)) s = a
    rw [loadWord _ _ _ _ _ permit₀]
    simpa [a, usedWord] using nextSite base 0 (s.writeReg64 (g 3) (usedWord s)) pc
  have op₁ : (program base).evalInst instructions[1] a = b := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 4) (.Offset (g 2) 0)) a = b
    rw [loadWord _ _ _ _ _ permit₁]
    simpa [b, countWord] using nextSite base 1 (a.writeReg64 (g 4) (countWord s)) rfl
  have op₂ : (program base).evalInst instructions[2] b = c := by
    change (program base).evalInst (.moveWide .W64 .MOVZ (g 5) 7440 0) b = c
    rw [movWord]
    exact nextSite base 2 _ rfl
  have op₃ : (program base).evalInst instructions[3] c = afterHeaders base s := by
    change (program base).evalInst (.addSubShift .W64 .SUBS (g 5) (g 5) (g 3) .LSL 0) c = _
    rw [subWord, nextSite base 3 _ rfl]
    change _ = _
    simp [afterHeaders, a, b, c, State.setPC, State.writeReg64, State.setPState,
      State.readReg64, RegFile.read, RegFile.write]
    funext i
    by_cases h : i = 5#5 <;> simp [h]
  unfold headersTrace
  apply advance ⟨0, by decide⟩ pc (away 0 (by decide)) live img op₀ ?_
  · apply advance (s := a) ⟨1, by decide⟩ rfl (away 1 (by decide)) live img op₁ ?_
    · apply advance (s := b) ⟨2, by decide⟩ rfl (away 2 (by decide)) live img op₂ rfl
      apply advance (s := c) ⟨3, by decide⟩ rfl (away 3 (by decide)) live img op₃ rfl
      exact .atEnd _
    · simp [observe, instructions, evalAddrMode, a, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, State.setPC, readEvent]
  · simp [observe, instructions, evalAddrMode, pc, readEvent]

def withinTrace (base : Word) : List Access := [plain base 4, plain base 5, plain base 6]

def afterChecks (base : Word) (s : CPU) : CPU :=
  let t := afterHeaders base s
  if 7440#64 < usedWord s then t.setPC (site base 18)
  else
    (t.setPState (compareFlags (7440 - usedWord s) (countWord s))).setPC
      (site base (if 7440#64 - usedWord s < countWord s then 18 else 7))

def checksTrace (base : Word) (s : CPU) : List Access :=
  if 7440#64 < usedWord s then [plain base 4] else withinTrace base

theorem checkCapacity (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume (afterHeaders base s) (checksTrace base s) (afterChecks base s) := by
  let h := afterHeaders base s
  have op₄ :
      (program base).evalInst instructions[4] h =
        h.setPC (site base (if 7440#64 < usedWord s then 18 else 5)) := by
    change (program base).evalInst (.bCond .CC 56) h = _
    rw [condBranch base h 4 18 56 .CC rfl (by decide +kernel)]
    change h.setPC (site base (if ConditionHolds .CC (compareFlags 7440 (usedWord s))
      then 18 else 5)) = _
    rw [condLT]
    simp only [decide_eq_true_eq]
    rfl
  by_cases first : 7440#64 < usedWord s
  · have op := op₄
    rw [if_pos first] at op
    simp only [checksTrace, afterChecks, if_pos first]
    exact advance (s := h) ⟨4, by decide⟩ rfl (away 4 (by decide)) live img op rfl (.atEnd _)
  · let a := h.setPC (site base 5)
    let b := (a.setPState (compareFlags (7440 - usedWord s) (countWord s))).setPC (site base 6)
    have op := op₄
    rw [if_neg first] at op
    have op₅ : (program base).evalInst instructions[5] a = b := by
      change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 5) (g 4) .LSL 0) a = b
      rw [compareReg]
      exact nextSite base 5 _ rfl
    have op₆ : (program base).evalInst instructions[6] b = afterChecks base s := by
      change (program base).evalInst (.bCond .CC 48) b = _
      rw [condBranch base b 6 18 48 .CC rfl (by decide +kernel)]
      change b.setPC (site base (if ConditionHolds .CC (compareFlags (7440 - usedWord s) (countWord s))
        then 18 else 7)) = _
      simp only [afterChecks, if_neg first, condLT, decide_eq_true_eq]
      rfl
    simp only [checksTrace, if_neg first, withinTrace]
    exact advance (s := h) ⟨4, by decide⟩ rfl (away 4 (by decide)) live img op rfl <|
      advance (s := a) ⟨5, by decide⟩ rfl (away 5 (by decide)) live img op₅ rfl <|
      advance (s := b) ⟨6, by decide⟩ rfl (away 6 (by decide)) live img op₆ rfl <|
      .atEnd _


def afterSetup (base : Word) (s : CPU) : CPU :=
  let sum := reg s 3 + reg s 4
  let dest := atOffset (reg s 0) 8 + reg s 3
  let t := (s.writeReg64 (g 6) sum).writeReg64 (g 5) dest
  t.setPC (site base (if reg s 4 = 0 then 15 else 11))

theorem setupCursor (pc : s.pc = site base 7) (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume s ([7,8,9,10].map (plain base)) (afterSetup base s) := by
  let a := (s.writeReg64 (g 6) (reg s 3 + reg s 4)).setPC (site base 8)
  let b := (a.writeReg64 (g 5) (atOffset (reg s 0) 8)).setPC (site base 9)
  let c := (b.writeReg64 (g 5) (atOffset (reg s 0) 8 + reg s 3)).setPC (site base 10)
  have op₇ : (program base).evalInst instructions[7] s = a := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 6) (g 3) (g 4) .LSL 0) s = _
    rw [addWord]
    exact nextSite base 7 _ pc
  have op₈ : (program base).evalInst instructions[8] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd,
      a, b, atOffset, State.advancePC, State.setPC, pcAdvance, State.readReg, State.writeReg,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have op₉ : (program base).evalInst instructions[9] b = c := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 5) (g 5) (g 3) .LSL 0) b = _
    rw [addWord, nextSite base 9 _ rfl]
    simp [a, b, c, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have target : site base 10 + 20#64 = site base 15 := by
    change base + 40#64 + 20#64 = base + 60#64
    bv_omega
  have zero : (program base).evalInst instructions[10] c = afterSetup base s := by
    by_cases h : s.regs.regs 4#5 = 0#64 <;>
      simp [instructions, Program.evalInst, execInstWithSvc, State.readReg, h, target,
        a, b, c, afterSetup, State.advancePC, State.setPC, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, pcAdvance] <;>
      (funext i; by_cases hi : i = 5#5 <;> simp [hi])
  refine advance ⟨7, by decide⟩ pc (away 7 (by decide)) live img op₇ ?_ ?_
  · simp [observe, instructions, pc, plain]
  · exact advance (s := a) ⟨8, by decide⟩ rfl (away 8 (by decide)) live img op₈ rfl <|
      advance (s := b) ⟨9, by decide⟩ rfl (away 9 (by decide)) live img op₉ rfl <|
      advance (s := c) ⟨10, by decide⟩ rfl (away 10 (by decide)) live img zero rfl <|
      .atEnd _

def published (base : Word) (s : CPU) : CPU :=
  (s.setMem (s.mem.write64 (reg s 0) (reg s 6))).setPC (site base 16)

theorem publishCount (pc : s.pc = site base 15) (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (permit : s.mem.canWrite (reg s 0) 8 = true) :
    Segment base resume s [writeEvent base 15 (reg s 0) 8] (published base s) := by
  have op : (program base).evalInst instructions[15] s = published base s := by
    change s.mem.canWrite (s.readReg64 (g 0#5)) 8 = true at permit
    simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, permit, published,
      State.advancePC, State.setPC, State.setMem, pc, pcAdvance]
  refine advance ⟨15, by decide⟩ pc (away 15 (by decide)) live img op ?_ (.atEnd _)
  simp [observe, instructions, evalAddrMode, pc, writeEvent]

def returned (resume : Word) (status : Word) (s : CPU) : CPU :=
  (s.writeReg64 (g 0) status).setPC resume

theorem finish (rejected : Bool)
    (pc : s.pc = site base (if rejected then 18 else 16))
    (away : ∀ i < 20, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) (link : reg s 30 = resume) :
    Steps base resume s
      ((if rejected then [18,19] else [16,17]).map (plain base))
      (returned resume (if rejected then 1 else 0) s) := by
  cases rejected
  · change s.pc = site base 16 at pc
    let a := (s.writeReg64 (g 0) 0).setPC (site base 17)
    have op₁ : (program base).evalInst instructions[16] s = a := by
      change (program base).evalInst (.moveWide .W64 .MOVZ (g 0) 0 0) s = _
      rw [movWord]
      exact nextSite base 16 _ pc
    have op₂ : (program base).evalInst instructions[17] a = returned resume 0 s := by
      simp [instructions, Program.evalInst, execInstWithSvc, a, returned, State.setPC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      exact link
    have observed₁ : observe instructions[16] s = plain base 16 := by
      simp [observe, instructions, pc, plain]
    have fetched₁ := fetchImage img ⟨16, by decide⟩
    have fetched₂ := fetchImage img ⟨17, by decide⟩
    change (program base).fetchMem a.mem a.pc = some instructions[17] at fetched₂
    change Steps base resume s [plain base 16, plain base 17] (returned resume 0 s)
    rw [← observed₁]
    rw [← pc] at fetched₁
    refine Steps.step (pc ▸ away 16 (by decide)) live fetched₁ ?_
    rw [op₁]
    change Steps base resume a [observe instructions[17] a] (returned resume 0 s)
    refine Steps.step (away 17 (by decide)) live fetched₂ ?_
    rw [op₂]
    exact Steps.returned _ rfl live
  · change s.pc = site base 18 at pc
    let a := (s.writeReg64 (g 0) 1).setPC (site base 19)
    have op₁ : (program base).evalInst instructions[18] s = a := by
      change (program base).evalInst (.moveWide .W64 .MOVZ (g 0) 1 0) s = _
      rw [movWord]
      exact nextSite base 18 _ pc
    have op₂ : (program base).evalInst instructions[19] a = returned resume 1 s := by
      simp [instructions, Program.evalInst, execInstWithSvc, a, returned, State.setPC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      exact link
    have observed₁ : observe instructions[18] s = plain base 18 := by
      simp [observe, instructions, pc, plain]
    have fetched₁ := fetchImage img ⟨18, by decide⟩
    have fetched₂ := fetchImage img ⟨19, by decide⟩
    change (program base).fetchMem a.mem a.pc = some instructions[19] at fetched₂
    change Steps base resume s [plain base 18, plain base 19] (returned resume 1 s)
    rw [← observed₁]
    rw [← pc] at fetched₁
    refine Steps.step (pc ▸ away 18 (by decide)) live fetched₁ ?_
    rw [op₁]
    change Steps base resume a [observe instructions[19] a] (returned resume 1 s)
    refine Steps.step (away 19 (by decide)) live fetched₂ ?_
    rw [op₂]
    exact Steps.returned _ rfl live

end Head

end Quic.AppendIn.Leaf.ARM64
