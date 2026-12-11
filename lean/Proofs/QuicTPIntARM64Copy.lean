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

end Quic.TPInt.ARM64
