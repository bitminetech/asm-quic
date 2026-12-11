import Expected.QuicTPIntARM64Copy
import Proofs.QuicTPIntARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def setupOffsets : List Nat := [8, 10, 11, 12, 13]

private def copyInst : Nat → Instr
  | 8 => .cbz .W64 false .x0 8
  | 10 => .ldr .W64 .X64 false .x0 (.Offset .sp 64)
  | 11 => .addSubImm .W64 .ADD .x1 .sp 56 false
  | 12 => .ldr .W64 .X64 false .x2 (.Offset .sp 48)
  | _ => .addSubShift .W64 .ADD .x3 .x0 .x2 .LSL 0

private theorem copySetupDecoded :
    ∀ (stage : Fin 3) (j : Fin 5),
      let i := setupOffsets[j.val]!
      decode words[writerSetup stage + i]! = some (copyInst i) := by
  decide +kernel

private theorem setupFetch {base : Word} {stage : Fin 3} {s : State}
    (image : HasImage base s.mem) (j : Fin 5)
    (pc : s.pc = addr base (writerSetup stage + setupOffsets[j.val]!)) :
    (program base).fetchMem s.mem s.pc = some (copyInst setupOffsets[j.val]!) := by
  have offset : ∀ k : Fin 5, setupOffsets[k.val]! ≤ 13 := by decide +kernel
  have index : writerSetup stage + setupOffsets[j.val]! < words.length := by
    have := stage.isLt
    have := offset j
    change writerSetup stage + setupOffsets[j.val]! < 100
    unfold writerSetup
    omega
  rw [pc, fetch_equal.2.1 base _ ⟨_, index⟩ image]
  have decoded := copySetupDecoded stage j
  dsimp only at decoded
  rwa [getElem!_pos words (writerSetup stage + setupOffsets[j.val]!) index] at decoded

private theorem nextAddress (base : Word) (i n : Nat) :
    addr base i + BitVec.ofNat 64 (4 * n) = addr base (i + n) := by
  simp only [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem nextWord (base : Word) (i : Nat) :
    addr base i + 4#64 = addr base (i + 1) := nextAddress base i 1

private theorem skipWord (base : Word) (i : Nat) :
    addr base i + 8#64 = addr base (i + 2) := nextAddress base i 2

private theorem stackLoad (p : Program) (s : State) (r : Reg) (off : Word)
    (aligned : s.spAligned = true) (access : s.mem.canRead (s.sp + off) 8 = true)
    :
    p.evalInst (.ldr .W64 .X64 false r (.Offset .sp off)) s =
      (s.writeReg64 r (s.mem.read64 (s.sp + off))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8) then _ else _) = _
  rw [access]
  rfl

private theorem addWords (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

private theorem stepExplicit {base : Word} {s q t : State} {i : Instr}
    {trace : List Observation} (live : s.status = .Running)
    (fetch : (program base).fetchMem s.mem s.pc = some i)
    (eval : (program base).evalInst i s = q)
    (tail : Fetched base q trace t) : Fetched base s (observe s i :: trace) t :=
  .next live fetch (eval.symm ▸ tail)

private theorem endAdd (p : Program) (s : State) :
    p.evalInst (copyInst 13) s =
      (s.writeReg64 .x3 (ptr s 0 + ptr s 2)).advancePC := by
  simp [copyInst, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, State.setPState, ptr, addWords]

theorem copy_setup_equal : CopySetupExpected := by
  intro base stage s e
  let start := writerSetup stage
  let b := s.setPC (addr base (start + 10))
  let c := (b.writeReg64 .x0 (copyDestination s)).setPC (addr base (start + 11))
  let d := (c.writeReg64 .x1 (copySource s)).setPC (addr base (start + 12))
  let f := (d.writeReg64 .x2 (copyWidth s)).setPC (addr base (start + 13))
  let t := (f.writeReg64 .x3 (copyDestination s + copyWidth s)).setPC (addr base (start + 14))
  have branch : (program base).evalInst (copyInst 8) s = b := by
    change (if _ then _ else _) = _
    have z : s.readReg64 .x0 = 0 := e.success
    simp [State.readReg, z, b, e.pc, writerResume, start, skipWord]
  have readCursor : (program base).evalInst (copyInst 10) b = c := by
    rw [copyInst, stackLoad (program base) b .x0 64 e.stackAligned e.cursorReadable]
    change _ = _
    simp [c, b, State.advancePC, copyDestination, State.writeReg64, State.setPC, nextWord]
  have source : (program base).evalInst (copyInst 11) c = d := by
    change (c.writeReg64 .x1 (AddWithCarry64 c.sp 56 false).1).advancePC = d
    rw [addWords]
    simp [d, c, b, copySource, State.advancePC, State.writeReg64, State.setPC, nextWord]
  have readWidth : (program base).evalInst (copyInst 12) d = f := by
    rw [copyInst, stackLoad (program base) d .x2 48 e.stackAligned e.widthReadable]
    simp [f, d, c, b, State.advancePC, copyWidth, State.writeReg64, State.setPC, nextWord]
  have endPointer : (program base).evalInst (copyInst 13) f = t := by
    rw [endAdd]
    simp [t, f, d, c, b, ptr, State.readReg64, RegFile.read, RegFile.write,
      State.advancePC, State.writeReg64, State.setPC, nextWord]
  have step0 := setupFetch e.image (s := s) 0 e.pc
  have step1 := setupFetch e.image (s := b) 1 rfl
  have step2 := setupFetch e.image (s := c) 2 rfl
  have step3 := setupFetch e.image (s := d) 3 rfl
  have step4 := setupFetch e.image (s := f) 4 rfl
  change _ = some (copyInst 8) at step0
  change _ = some (copyInst 10) at step1
  change _ = some (copyInst 11) at step2
  change _ = some (copyInst 12) at step3
  change _ = some (copyInst 13) at step4
  have walk := stepExplicit e.live step0 branch
    (stepExplicit e.live step1 readCursor
      (stepExplicit e.live step2 source
        (stepExplicit e.live step3 readWidth
          (stepExplicit e.live step4 endPointer (Fetched.done (base := base) t)))))
  refine ⟨t, ?_, rfl, e.live, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [copySetupTrace, observe, e.pc, writerResume, copyInst, b, c, d, f,
      State.readReg64, State.setPC, State.writeReg64] using walk
  all_goals try rfl
  · intro i hi
    have h0 : i ≠ 0#5 := by bv_omega
    have h1 : i ≠ 1#5 := by bv_omega
    have h2 : i ≠ 2#5 := by bv_omega
    have h3 : i ≠ 3#5 := by bv_omega
    simp [t, f, d, c, b, ptr, State.readReg64, RegFile.read, RegFile.write,
      State.writeReg64, State.setPC, h0, h1, h2, h3]

private def iterationInst : Nat → Instr
  | 0 => .ldr .W32 .B8 false (.gpr 4) (.PostIndex .x1 1)
  | 1 => .str .B8 (.gpr 4) (.PostIndex .x0 1)
  | 2 => .addSubShift .W64 .SUBS .xzr .x0 .x3 .LSL 0
  | _ => .bCond .NE (-12)

private theorem iterationDecoded :
    ∀ (stage : Fin 3) (i : Fin 4),
      decode words[copyHead stage + i.val]! = some (iterationInst i.val) := by
  decide +kernel

private theorem iterationFetch {base : Word} {stage : Fin 3} {s : State} (i : Fin 4)
    (pc : s.pc = addr base (copyHead stage + i.val)) (image : HasImage base s.mem) :
    (program base).fetchMem s.mem s.pc = some (iterationInst i.val) := by
  have index : copyHead stage + i.val < words.length := by
    have := stage.isLt
    have := i.isLt
    change copyHead stage + i.val < 100
    unfold copyHead writerSetup
    omega
  rw [pc, fetch_equal.2.1 base _ ⟨_, index⟩ image]
  have decoded := iterationDecoded stage i
  rwa [getElem!_pos words (copyHead stage + i.val) index] at decoded

private theorem copyImage {base : Word} {m : Memory} {dst : Word} (value : BitVec 8)
    (image : HasImage base m) (apartCode : ∀ k, k < 400 → base + BitVec.ofNat 64 k ≠ dst) :
    HasImage base (m.write8 dst value) := by
  intro i
  obtain ⟨aligned, exec, data⟩ := image i
  have stable (j : Nat) (hj : j < 4) :
      (m.write8 dst value).cells (addr base i.val + BitVec.ofNat 64 j) =
        m.cells (addr base i.val + BitVec.ofNat 64 j) := by
    have bound : 4 * i.val + j < 400 := by have := i.isLt; change i.val < 100 at this; omega
    have sep := apartCode (4 * i.val + j) bound
    simp only [addr, BitVec.add_assoc, ← BitVec.ofNat_add, Memory.write8, if_neg sep]
  have permissions : (m.write8 dst value).canExec (addr base i.val) 4 = m.canExec (addr base i.val) 4 := by
    have stable0 := stable 0 (by decide)
    have stable1 := stable 1 (by decide)
    have stable2 := stable 2 (by decide)
    have stable3 := stable 3 (by decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at stable0 stable1 stable2 stable3
    simp [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, stable0, stable1,
      stable2, stable3]
  exact ⟨aligned, permissions.trans exec,
    (by simpa only [Memory.read32, Memory.read8, stable 0 (by decide), stable 1 (by decide),
      stable 2 (by decide), stable 3 (by decide)] using data)⟩

private theorem copyLoad (p : Program) (s : State)
    (allowed : s.mem.canRead (ptr s 1) 1 = true) :
    p.evalInst (iterationInst 0) s =
      ((s.writeReg64 (.gpr 4) ((s.mem.read8 (ptr s 1)).zeroExtend 64)).writeReg64
        .x1 (ptr s 1 + 1)).advancePC := by
  change s.mem.canRead (s.regs.read 1#5) 1 = true at allowed
  simp [iterationInst, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, allowed,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, ptr, RegFile.write]
  have commute (a b : Word) :
      (fun i : BitVec 5 => if i = 4#5 then a else if i = 1#5 then b else s.regs.regs i) =
      (fun i : BitVec 5 => if i = 1#5 then b else if i = 4#5 then a else s.regs.regs i) := by
    funext i
    by_cases h1 : i = 1#5 <;> by_cases h4 : i = 4#5 <;> simp_all
  rw [commute]

private theorem copyStore (p : Program) (s : State)
    (allowed : s.mem.canWrite (ptr s 0) 1 = true) :
    p.evalInst (iterationInst 1) s =
      ((s.setMem (s.mem.write8 (ptr s 0) ((ptr s 4).truncate 8))).writeReg64
        .x0 (ptr s 0 + 1)).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at allowed
  simp [iterationInst, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, allowed,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, ptr, RegFile.write]

private def comparisonFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem copyCompare (p : Program) (s : State) :
    p.evalInst (iterationInst 2) s =
      (s.setPState (comparisonFlags (ptr s 0) (ptr s 3))).advancePC := by
  simp [iterationInst, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, comparisonFlags, State.readReg, State.writeReg,
    State.writeReg64, State.setPState, ptr]

private theorem compareZero (a b : Word) :
    (comparisonFlags a b).z = decide (a = b) := by
  change (((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64) == 0#64) =
    decide (a = b)
  have diff : (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = a - b := by
    bv_omega
  rw [diff]
  by_cases eq : a = b
  · simp [eq]
  · have nz : a - b ≠ 0#64 := by bv_omega
    simp [eq, nz]

private theorem back (base : Word) (i : Nat) : addr base (i + 3) + (-12#64) = addr base i := by
  rw [← nextAddress base i 3]
  bv_omega

theorem copy_iteration_equal : CopyIterationExpected := by
  intro base stage s e
  let h := copyHead stage
  let byte := s.mem.read8 (ptr s 1)
  let b := ((s.writeReg64 (.gpr 4) (byte.zeroExtend 64)).writeReg64 .x1 (ptr s 1 + 1)).setPC
    (addr base (h + 1))
  let c := ((b.setMem (s.mem.write8 (ptr s 0) byte)).writeReg64 .x0 (ptr s 0 + 1)).setPC
    (addr base (h + 2))
  let flags := comparisonFlags (ptr s 0 + 1) (ptr s 3)
  let d := (c.setPState flags).setPC (addr base (h + 3))
  let dstPC := if ptr s 0 + 1 = ptr s 3 then addr base (h + 4) else addr base h
  let t := d.setPC dstPC
  have loaded : (program base).evalInst (iterationInst 0) s = b := by
    rw [copyLoad _ _ e.readable]
    simp [b, byte, State.advancePC, State.writeReg64, State.setPC, e.pc, h, nextWord]
  have wr : b.mem.canWrite (ptr b 0) 1 = true := by
    simpa [b, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      using e.writable
  have stored : (program base).evalInst (iterationInst 1) b = c := by
    rw [copyStore _ _ wr]
    simp [c, b, ptr, State.setMem, State.advancePC, State.writeReg64, State.setPC, State.readReg64,
      RegFile.read, RegFile.write, nextWord]
  have compared : (program base).evalInst (iterationInst 2) c = d := by
    rw [copyCompare]
    simp [d, flags, c, b, ptr, State.setPState, State.setMem, State.advancePC,
      State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write, nextWord]
  have branched : (program base).evalInst (iterationInst 3) d = t := by
    change (if ConditionHolds .NE d.pstate then d.setPC (d.pc + (-12#64)) else d.advancePC) = t
    by_cases final : ptr s 0#5 + 1#64 = ptr s 3#5 <;>
      simp [t, dstPC, d, flags, final, ConditionHolds, compareZero, State.setPState,
        State.setPC, State.advancePC, nextWord]
    exact back base h
  have modified : HasImage base c.mem := copyImage byte e.image e.codeSeparate
  have fs := iterationFetch 0 (s := s) e.pc e.image
  have fb := iterationFetch (stage := stage) 1 (s := b) rfl e.image
  have fc := iterationFetch (stage := stage) 2 (s := c) rfl modified
  have fd := iterationFetch (stage := stage) 3 (s := d) rfl modified
  have walk := stepExplicit e.live fs loaded
    (stepExplicit e.live fb stored
      (stepExplicit e.live fc compared
        (stepExplicit e.live fd branched (Fetched.done (base := base) t))))
  refine ⟨t, ?_, rfl, e.live, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [copyIterationTrace, iterationInst, observe, e.pc, d, c, b, h,
      ptr, State.setPState, State.setMem, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write] using walk
  · intro i h0 h1 h4
    change i ≠ 0#5 at h0
    change i ≠ 1#5 at h1
    change i ≠ 4#5 at h4
    simp [t, d, c, b, ptr, State.setPState, State.setMem, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, h0, h1, h4]

end Quic.TPInt.ARM64
