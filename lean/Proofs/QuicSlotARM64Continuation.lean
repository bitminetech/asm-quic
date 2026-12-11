import Expected.QuicSlotARM64Continuation
import Proofs.QuicSlotARM64Stages

namespace Quic.Slot.ARM64
open Arm64 Quic.Put24.Contract
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def bytes : List UInt8 :=
  [0xe0, 0x13, 0x40, 0xf9, 0x40, 0x00, 0x00, 0xb4, 0x60, 0x03,
    0x00, 0x8b, 0xfd, 0x7b, 0xc3, 0xa8, 0xc0, 0x03, 0x5f, 0xd6]
private def loadOffset : Instr := .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)
private def skip : Instr := .cbz .W64 false (.gpr 0) 8
private def add : Instr := .addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0
private def restore : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 48)
private def returnOp : Instr := .ret .lr

private theorem savedBytes {p} {load : Load p} {site s}
    (profile : p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm) (entry : ContinueEntry load site s) :
    site.continuation = bytes := by
  rcases profile with rfl | rfl | rfl <;>
    have member := entry.member <;>
    simp only [Registered.incoming, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl <;> rfl

private theorem retire {p} {load : Load p} {site s u v t events inst}
    (entry : ContinueEntry load site s) (raw : site.continuation = bytes)
    (index : Nat) (bound : index < 5) (kept : u.mem = s.mem)
    (live : u.status = .Running) (pc : u.pc = load.actualCall + 4 + BitVec.ofNat 64 (4 * index))
    (decodes : Arm64.decode (continuationWords[index]?.getD 0) = some inst)
    (step : (continuationProgram (load.actualCall + 4)).evalInst inst u = v)
    (tail : Continued (continuationProgram (load.actualCall + 4)) v events t) :
    Continued (continuationProgram (load.actualCall + 4)) u (observeContinuation u inst :: events) t := by
  apply Continued.next live
  · have ⟨aligned, executable⟩ := entry.exec index bound
    rw [pc, kept]
    have b (j : Nat) (small : j < 4) :
        s.mem.read8 (load.actualCall + 4 + BitVec.ofNat 64 (4 * index) + BitVec.ofNat 64 j) =
          (bytes[4 * index + j]'(by change 4 * index + j < 20; omega)).toBitVec := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let k := 4 * index + j
      have h : k < site.continuation.length := by rw [raw]; change k < 20; dsimp [k]; omega
      have observed := entry.loaded k (by dsimp [k]; omega) h
      have byte := congrArg (fun data : List UInt8 => (data[k]?.getD 0).toBitVec) raw
      have inside : k < bytes.length := by change k < 20; dsimp [k]; omega
      change (site.continuation[k]?.getD 0).toBitVec = (bytes[k]?.getD 0).toBitVec at byte
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem inside] at byte
      exact observed.trans byte
    have read :
        s.mem.read32 (load.actualCall + 4 + BitVec.ofNat 64 (4 * index)) =
          continuationWords[index]?.getD 0 := by
      simp only [Memory.read32, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
      have sites : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
      rcases sites with rfl | rfl | rfl | rfl | rfl <;> simp [bytes, continuationWords] <;> decide +kernel
    simp only [continuationProgram, Program.fetchMem, aligned, executable, read, decodes, Bool.not_true]
    rfl
  · rw [step]
    exact tail

private def offset (s : State) := s.mem.read64 (s.sp + 32)
private def loaded (s : State) := (s.writeReg64 (.gpr 0) (offset s)).advancePC
private def branched (s : State) := s.setPC (s.pc + if s.readReg64 (.gpr 0) = 0 then 8 else 4)
private def adjusted (s : State) :=
  (s.writeReg64 (.gpr 0) (s.readReg64 (.gpr 27) + s.readReg64 (.gpr 0))).advancePC
private def frame (s : State) :=
  let fp := s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)
  let lr := fp.writeReg64 .lr (s.mem.read64 (s.sp + 8))
  (lr.writeReg64 .sp (s.sp + 48)).advancePC

private theorem doLoad (base : Word) (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 32) 8 = true) :
    (continuationProgram base).evalInst loadOffset s = loaded s := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + 32) 8) then _ else _) = _
  rw [readable]
  rfl

private theorem doBranch (base : Word) (s : State) : (continuationProgram base).evalInst skip s = branched s := by
  unfold skip branched
  change (if s.readReg64 (.gpr 0) == 0 then s.setPC (s.pc + 8) else s.advancePC) = _
  by_cases h : s.readReg64 (.gpr 0#5) = 0#64 <;> simp [h, State.advancePC, State.setPC]

private theorem doFrame (base : Word) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (continuationProgram base).evalInst restore s = frame s := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem executes_continuation : ContinueMachineExpected := by
  intro p load site s profile entry
  dsimp only
  let base := load.actualCall + 4
  let a := loaded s
  let b := branched a
  have raw := savedBytes profile entry
  have live := entry.live
  have pc : s.pc = base := entry.pc
  have pcA : a.pc = base + 4 := by simp [a, loaded, State.advancePC, State.writeReg64, State.setPC, pc]
  have out : a.readReg64 (.gpr 0) = offset s := by
    simp [a, loaded, State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have ending (u : State) (memory : u.mem = s.mem) (stack : u.sp = s.sp)
      (running : u.status = .Running) (at12 : u.pc = base + 12) :
      Continued (continuationProgram base) u
        [observeContinuation u restore, observeContinuation (frame u) returnOp]
        ((frame u).setPC (s.mem.read64 (s.sp + 8))) := by
    have start : u.spAligned = true := by simpa [State.spAligned, stack] using entry.stackAligned
    have left : u.mem.canRead u.sp 8 = true := by simpa [memory, stack] using entry.readers.2.1
    have right : u.mem.canRead (u.sp + 8) 8 = true := by simpa [memory, stack] using entry.readers.2.2
    refine retire entry raw 3 (by decide) memory running at12 (by decide +kernel)
      (doFrame base u start left right) ?_
    have p16 : (frame u).pc = base + 16 := by
      simp [frame, State.setPC, State.advancePC, State.writeReg64, at12, BitVec.add_assoc]
    have done : (continuationProgram base).evalInst returnOp (frame u) =
        (frame u).setPC (s.mem.read64 (s.sp + 8)) := by
      change (frame u).setPC ((frame u).readReg64 .lr) = _
      simp [frame, State.setPC, State.advancePC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write, memory, stack]
    exact retire entry raw 4 (by decide) memory running p16 (by decide +kernel) done (.done _)
  by_cases zero : s.mem.read64 (s.sp + 32#64) = 0#64
  · have pb : b.pc = base + 12 := by
      change a.pc + (if a.readReg64 (.gpr 0) = 0 then _ else _) = _
      rw [pcA, out, if_pos (show offset s = 0 from zero), BitVec.add_assoc]
      rfl
    let t := (frame b).setPC (s.mem.read64 (s.sp + 8))
    let trace := [observeContinuation s loadOffset, observeContinuation a skip,
      observeContinuation b restore, observeContinuation (frame b) returnOp]
    refine ⟨trace, t, ?_, ?_, rfl, rfl, live, rfl, ?_, ?_, ?_, ?_⟩
    · exact retire entry raw 0 (by decide) rfl live (by simpa using pc) (by decide +kernel)
        (doLoad _ _ entry.stackAligned entry.readers.1)
        (retire entry raw 1 (by decide) rfl live pcA (by decide +kernel) (doBranch _ _)
          (ending b rfl rfl live pb))
    · simp [trace, observeContinuation, observe, loadOffset, skip, restore, returnOp, pc, pcA, pb,
        frame, State.advancePC, State.writeReg64, State.setPC, State.readReg64, zero, BitVec.add_assoc, base] <;> (repeat' constructor) <;> rfl
    all_goals simp [t, frame, b, branched, a, loaded, offset, pointer, zero, State.setPC, State.advancePC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    intro r h0 h29 h30
    simp [h0, h29, h30]
  · have pb : b.pc = base + 8 := by
      change a.pc + (if a.readReg64 (.gpr 0) = 0 then _ else _) = _
      rw [pcA, out, if_neg (show offset s ≠ 0 from zero), BitVec.add_assoc]
      rfl
    let c := adjusted b
    have p12 : c.pc = base + 12 := by
      simp [c, adjusted, State.advancePC, State.writeReg64, State.setPC, pb, BitVec.add_assoc]
    have added : (continuationProgram base).evalInst add b = c := by
      simp [c, add, adjusted, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
        shiftVal, shift64, State.readReg, State.writeReg, addValue]
    let t := (frame c).setPC (s.mem.read64 (s.sp + 8))
    let trace := [observeContinuation s loadOffset, observeContinuation a skip, observeContinuation b add,
      observeContinuation c restore, observeContinuation (frame c) returnOp]
    refine ⟨trace, t, ?_, ?_, rfl, rfl, live, rfl, ?_, ?_, ?_, ?_⟩
    · exact retire entry raw 0 (by decide) rfl live (by simpa using pc) (by decide +kernel)
        (doLoad _ _ entry.stackAligned entry.readers.1)
        (retire entry raw 1 (by decide) rfl live pcA (by decide +kernel) (doBranch _ _)
          (retire entry raw 2 (by decide) rfl live pb (by decide +kernel) added
            (ending c rfl rfl live p12)))
    · simp [trace, observeContinuation, observe, loadOffset, skip, add, restore, returnOp, pc, pcA, pb, p12,
        frame, State.advancePC, State.writeReg64, State.setPC, State.readReg64, zero, BitVec.add_assoc, base] <;> (repeat' constructor) <;> rfl
    all_goals simp [t, frame, c, adjusted, b, branched, a, loaded, offset, pointer, zero, State.setPC, State.advancePC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    intro r h0 h29 h30
    simp [h0, h29, h30]

end Quic.Slot.ARM64
