import Expected.QuicCertMessageARM64
import Std.Tactic.BVDecide

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline
abbrev CPU := Arm64.State

def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 4) (.Offset (g 1) 0),
   .cbz .W64 false (g 4) 176,
   .addSubImm .W64 .SUBS .xzr (g 4) 512 false,
   .bCond .HI 168,
   .ldr .W64 .X64 false (g 5) (.Offset (g 1) 8),
   .addSubShift .W64 .SUBS .xzr (g 4) (g 5) .LSL 0,
   .bCond .HI 156,
   .ldr .W64 .X64 false (g 5) (.Offset (g 1) 16),
   .ldr .W64 .X64 false (g 6) (.Offset (g 1) 24),
   .addSubShift .W64 .SUBS .xzr (g 5) (g 6) .LSL 0,
   .bCond .HI 140,
   .addSubShift .W64 .SUB (g 6) (g 6) (g 5) .LSL 0,
   .addSubImm .W64 .ADD (g 7) (g 4) 13 false,
   .addSubShift .W64 .SUBS .xzr (g 6) (g 7) .LSL 0,
   .bCond .CC 116,
   .addSubShift .W64 .ADD (g 2) (g 2) (g 5) .LSL 0,
   .moveWide .W32 .MOVZ (g 5) 11 0,
   .str .B8 (g 5) (.Offset (g 2) 0),
   .str .B8 .xzr (.Offset (g 2) 1),
   .addSubImm .W64 .ADD (g 5) (g 4) 9 false,
   .str .B8 (g 5) (.Offset (g 2) 3),
   .bitfield .W64 .UBFM (g 5) (g 5) 8 63,
   .str .B8 (g 5) (.Offset (g 2) 2),
   .str .B8 .xzr (.Offset (g 2) 4),
   .str .B8 .xzr (.Offset (g 2) 5),
   .addSubImm .W64 .ADD (g 5) (g 4) 5 false,
   .str .B8 (g 5) (.Offset (g 2) 7),
   .bitfield .W64 .UBFM (g 5) (g 5) 8 63,
   .str .B8 (g 5) (.Offset (g 2) 6),
   .str .B8 .xzr (.Offset (g 2) 8),
   .str .B8 (g 4) (.Offset (g 2) 10),
   .bitfield .W64 .UBFM (g 5) (g 4) 8 63,
   .str .B8 (g 5) (.Offset (g 2) 9),
   .addSubImm .W64 .ADD (g 2) (g 2) 11 false,
   .ldr .W32 .B8 false (g 5) (.PostIndex (g 0) 1),
   .str .B8 (g 5) (.PostIndex (g 2) 1),
   .addSubImm .W64 .SUBS (g 4) (g 4) 1 false,
   .bCond .NE (-12),
   .str .B8 .xzr (.Offset (g 2) 0),
   .str .B8 .xzr (.Offset (g 2) 1),
   .str .X64 (g 7) (.Offset (g 3) 0),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 0) 1 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 0) 2 0,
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
    (apart : ∀ j, j < 188 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : Image base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc :=  base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 47 := i.isLt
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
destination is separated from all 188 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : Image base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 188 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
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

theorem advance (i : Fin words.length) (pc : s.pc = site base i.val)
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

theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  change decide ((AddWithCarry64 a (~~~b) true).1 = 0) = _
  rw [subCarry]
  congr 1
  apply propext
  constructor <;> intro h <;> bv_omega

theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site atOffset
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

def plain (base : Word) (i : Nat) : Access := ⟨site base i, 4, none, none⟩
def readEvent (base : Word) (i : Nat) (a : Word) (w : Nat) : Access :=
  ⟨site base i, 4, some (a,w), none⟩
def writeEvent (base : Word) (i : Nat) (a : Word) (w : Nat) : Access :=
  ⟨site base i, 4, none, some (a,w)⟩

def byteTrace (base src dst : Word) : List Access :=
  [readEvent base 34 src 1, writeEvent base 35 dst 1, plain base 36, plain base 37]

def afterByte (base : Word) (s : CPU) : CPU :=
  let byte := s.mem.read8 (reg s 0)
  let loaded := (s.writeReg64 (g 0) (reg s 0 + 1)).writeReg64 (g 5) (byte.zeroExtend 64)
  let stored := (loaded.setMem (s.mem.write8 (reg s 2) byte)).writeReg64 (g 2) (reg s 2 + 1)
  let counted := (stored.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)
  counted.setPC (site base (if reg s 4 = 1 then 38 else 34))

theorem byteStep
    (pc : s.pc = site base 34)
    (away : ∀ i < 47, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (reg s 0) 1 = true) (write : s.mem.canWrite (reg s 2) 1 = true)
    (apart : ∀ j < 188, reg s 2 ≠ atOffset base j) :
    Segment base resume s (byteTrace base (reg s 0) (reg s 2)) (afterByte base s) := by
  let byte := s.mem.read8 (reg s 0)
  let a := ((s.writeReg64 (g 0) (reg s 0 + 1)).writeReg64 (g 5) (byte.zeroExtend 64)).setPC (site base 35)
  let b := ((a.setMem (s.mem.write8 (reg s 2) byte)).writeReg64 (g 2) (reg s 2 + 1)).setPC (site base 36)
  let c := ((b.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)).setPC (site base 37)
  have readReg : s.mem.canRead (s.regs.read 0#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 2#5) 1 = true := write
  have load : (program base).evalInst instructions[34] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, readReg, byte, a,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, pc, pcAdvance]
  have store : (program base).evalInst instructions[35] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, writeReg, byte, a, b,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, pcAdvance]
  have subOne (x : Word) :
      (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := subCarry x 1
  have decrease : (program base).evalInst instructions[36] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, subOne, evalAddSub, State.readReg,
      a, b, c, compareFlags, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 37 + (-12#64) = site base 34 := by
    change base + 148#64 + (-12#64) = base + 136#64
    bv_omega
  have branch : (program base).evalInst instructions[37] c = afterByte base s := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, c, afterByte, b, a,
      State.setPC, State.setPState, State.writeReg64, State.advancePC, State.setMem,
      byte, compareZero, pcAdvance]
    by_cases last : reg s 4#5 = 1#64
    · rw [if_pos last, if_pos last]
    · rw [if_neg last, if_neg last]
      have target : site base 37 + 18446744073709551604#64 = site base 34 := jump
      rw [target]
  have imgAfter : Image base b.mem := preserveImage img apart byte
  unfold byteTrace
  apply advance ⟨34, by decide⟩ pc (away 34 (by decide)) live img load ?_
  · apply advance (s := a) ⟨35, by decide⟩ rfl (away 35 (by decide)) live img store ?_
    · apply advance (s := b) ⟨36, by decide⟩ rfl (away 36 (by decide)) live imgAfter decrease rfl
      apply advance (s := c) ⟨37, by decide⟩ rfl (away 37 (by decide)) live imgAfter branch rfl
      exact .atEnd _
    · simp [observe, instructions, evalAddrMode, a, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, writeEvent]
  · simp [observe, instructions, evalAddrMode, pc, readEvent]


end Quic.CertMessage.ARM64
