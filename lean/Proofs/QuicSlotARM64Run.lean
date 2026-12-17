import Expected.QuicSlotARM64Run
import Proofs.QuicSlotARM64Stages
import Proofs.QuicSlotARM64Fetch

namespace Quic.Slot.ARM64

open Arm64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem retire {base : Word} {s u t : State} {events : List Observation}
    (i : Fin words.length)
    (h : HasImage base s.mem) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (running : s.status = .Running) (step : (program base).evalInst (instructionsAt i) s = u)
    (rest : Fetched (program base) u events t) :
    Fetched (program base) s (observe s (instructionsAt i) :: events) t := by
  apply Fetched.next running
  · rw [pc]
    obtain ⟨aligned, executable, word⟩ := h i
    simp only [program, Program.fetchMem, aligned, executable, word, decodeAt, Bool.not_true]
    rfl
  · rw [step]
    exact rest

/-- Branch conditions use the decoded architectural flags. These arithmetic
    lemmas compare those flags with the reference's unsigned handle fields. -/
private theorem indexCompare (handle count : Word) :
    ((handle.setWidth 32).setWidth 64).ult count = decide (index handle < count.toNat) := by
  simp [BitVec.ult, BitVec.toNat_setWidth, index]
  have inner : handle.toNat % 4294967296 < 18446744073709551616 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp [Nat.mod_eq_of_lt inner]

macro "slot_inst" : tactic =>
  `(tactic| simp only [instructionsAt, instructions, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some])

private theorem loadWord (p : Program) (s : State) (dst src : BitVec 5)
    (allowed : s.mem.canRead (s.readReg64 (.gpr src)) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) 0)) s =
      (s.writeReg64 (.gpr dst) (readInput s src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, MemWidth.bytes,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed,
    State.writeReg, readInput]

private theorem loadHalf (p : Program) (s : State) (dst src : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr src) + off) 4 = true) :
    p.evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (s.writeReg64 (.gpr dst) ((s.mem.read32 (s.readReg64 (.gpr src) + off)).setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, MemWidth.bytes,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed,
    State.writeReg, State.writeReg32]

private theorem addRegisters (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) + s.readReg64 (.gpr b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, addValue]

private theorem clear (p : Program) (s : State) (d : BitVec 5) :
    p.evalInst (.moveWide .W64 .MOVZ (.gpr d) 0 0) s = (s.writeReg64 (.gpr d) 0).advancePC := rfl

private theorem storeWord (p : Program) (s : State) (dst src : BitVec 5)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr dst)) 8 = true) :
    p.evalInst (.str .X64 (.gpr src) (.Offset (.gpr dst) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr dst)) (s.readReg64 (.gpr src)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, MemWidth.bytes,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

theorem runWithSystem : ∀ base s, Entry base s →
    ∃ trace t, Fetched (program base) s trace t ∧ trace = expectedTrace base s ∧
      t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.fpsr = s.fpsr ∧
      ReturnEffects s t := by
  intro base s e
  let p := program base
  let handle := readInput s 3
  let count := readInput s 1
  let low := (handle.setWidth 32).setWidth 64
  let stride := readInput s 2
  let table := readInput s 0
  let offset := slot s
  let address := candidateAddr s
  let gen := s.mem.read32 address
  let used := s.mem.read32 (address + 4)
  let output := s.readReg64 (.gpr 5)
  let target := s.readReg64 (.gpr 30)
  let dst := desired s
  have insideBool : low.ult count = decide (InRange s) := indexCompare handle count
  have inRange : InRange s ↔ index handle < count.toNat := Iff.rfl
  have current : Current s ↔ gen = generation handle := Iff.rfl
  have vacant : Vacant s ↔ used = 0 := Iff.rfl
  let s1 := (s.writeReg64 (.gpr 3) handle).setPC (base + 4)
  let s2 := (s1.writeReg64 (.gpr 6) count).setPC (base + 8)
  let s3 := (s2.writeReg64 (.gpr 7) low).setPC (base + 12)
  let s4 := (s3.setPState (AddWithCarry64 low (~~~count) true).2).setPC (base + 16)
  let s5 := s4.setPC (base + (if InRange s then 20 else 60))
  let s6 := (s5.writeReg64 (.gpr 6) stride).setPC (base + 24)
  let s7 := (s6.writeReg64 (.gpr 7) (low * stride)).setPC (base + 28)
  let s8 := (s7.writeReg64 (.gpr 6) table).setPC (base + 32)
  let s9 := (s8.writeReg64 (.gpr 7) offset).setPC (base + 36)
  let s10 := (s9.writeReg64 (.gpr 6) address).setPC (base + 40)
  let s11 := (s10.writeReg64 (.gpr 8) (gen.setWidth 64)).setPC (base + 44)
  let s12 := (s11.setPState (AddWithCarry64 (gen.setWidth 64) (~~~(handle >>> 32)) true).2).setPC (base + 48)
  let s13 := s12.setPC (base + (if Current s then 52 else 60))
  let s14 := (s13.writeReg64 (.gpr 8) (used.setWidth 64)).setPC (base + 56)
  let s15 := s14.setPC (base + (if Vacant s then 60 else 64))
  have step0 : p.evalInst (instructionsAt ⟨0, by decide⟩) s = s1 := by
    slot_inst
    rw [loadWord p s 3 3 e.handleReadable]
    simp [s1, handle, State.advancePC, State.setPC, State.writeReg64, e.pc]
  have step1 : p.evalInst (instructionsAt ⟨1, by decide⟩) s1 = s2 := by
    slot_inst
    have canRead : s1.mem.canRead (s1.readReg64 (.gpr 1)) 8 = true := by
      simpa [s1, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using e.countReadable
    rw [loadWord p s1 6 1 canRead]
    simp [s2, s1, count, readInput, State.advancePC, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have step2 : p.evalInst (instructionsAt ⟨2, by decide⟩) s2 = s3 := by
    slot_inst
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
      State.advancePC, State.setPC, State.writeReg, State.readReg, State.readReg32, State.writeReg32,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, s3, s2, s1, low, BitVec.add_assoc]
  have step3 : p.evalInst (instructionsAt ⟨3, by decide⟩) s3 = s4 := by
    slot_inst
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      State.setPState, State.advancePC, State.setPC, State.writeReg, State.readReg,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, s4, s3, s2, s1, BitVec.add_assoc]
  have step4 : p.evalInst (instructionsAt ⟨4, by decide⟩) s4 = s5 := by
    slot_inst
    by_cases inside : InRange s <;>
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, compareCarry, insideBool,
        State.advancePC, State.setPC, State.setPState, s5, s4, s3, s2, s1, BitVec.add_assoc,
        inside]
  have step5 (inside : InRange s) : p.evalInst (instructionsAt ⟨5, by decide⟩) s5 = s6 := by
    slot_inst
    have canRead : s5.mem.canRead (s5.readReg64 (.gpr 2)) 8 = true := by
      simpa [s5, s4, s3, s2, s1, State.setPState, State.setPC, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write] using e.strideReadable
    rw [loadWord p s5 6 2 canRead]
    simp [s6, s5, s4, s3, s2, s1, stride, readInput, State.setPState, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, inside, BitVec.add_assoc]
  have step6 : p.evalInst (instructionsAt ⟨6, by decide⟩) s6 = s7 := by
    slot_inst
    simp [Program.evalInst, execInstWithSvc, execDataProc3, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setPState,
      RegFile.read, RegFile.write, s7, s6, s5, s4, s3, s2, s1, BitVec.add_assoc]
  have step7 : p.evalInst (instructionsAt ⟨7, by decide⟩) s7 = s8 := by
    slot_inst
    have canRead : s7.mem.canRead (s7.readReg64 (.gpr 0)) 8 = true := by
      simpa [s7, s6, s5, s4, s3, s2, s1, State.setPState, State.setPC, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write] using e.tableReadable
    rw [loadWord p s7 6 0 canRead]
    simp [s8, s7, s6, s5, s4, s3, s2, s1, table, readInput, State.setPState, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have step8 : p.evalInst (instructionsAt ⟨8, by decide⟩) s8 = s9 := by
    slot_inst
    rw [addRegisters]
    simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, offset, slot, handle, low, stride, table, indexProduct,
      State.setPState, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have step9 : p.evalInst (instructionsAt ⟨9, by decide⟩) s9 = s10 := by
    slot_inst
    rw [addRegisters]
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, offset, address, candidateAddr,
      State.setPState, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have step10 (inside : InRange s) : p.evalInst (instructionsAt ⟨10, by decide⟩) s10 = s11 := by
    slot_inst
    have canRead : s10.mem.canRead (s10.readReg64 (.gpr 6) + 0) 4 = true := by
      simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, address,
        State.setPState, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
        using e.generationReadable inside
    rw [loadHalf _ _ _ _ _ canRead]
    simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, gen,
      State.setPState, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have step11 : p.evalInst (instructionsAt ⟨11, by decide⟩) s11 = s12 := by
    slot_inst
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      State.setPState, State.advancePC, State.setPC, State.writeReg, State.readReg,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, BitVec.add_assoc]
  have step12 : p.evalInst (instructionsAt ⟨12, by decide⟩) s12 = s13 := by
    slot_inst
    by_cases same : Current s
    · have eq := current.mp same
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, compareZero, ← highWidth,
        State.advancePC, State.setPC, State.setPState, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        s3, s2, s1, BitVec.add_assoc, same, eq]
    · have neq : gen ≠ generation handle := fun eq => same (current.mpr eq)
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, compareZero, ← highWidth, extends_eq,
        State.advancePC, State.setPC, State.setPState, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        s3, s2, s1, BitVec.add_assoc, same, neq]
  have step13 (inside : InRange s) (same : Current s) :
      p.evalInst (instructionsAt ⟨13, by decide⟩) s13 = s14 := by
    slot_inst
    have canRead : s13.mem.canRead (s13.readReg64 (.gpr 6) + 4) 4 = true := by
      simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, address,
        State.setPState, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
        using e.flagReadable inside same
    rw [loadHalf _ _ _ _ _ canRead]
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, used,
      State.setPState, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, same, BitVec.add_assoc]
  have step14 : p.evalInst (instructionsAt ⟨14, by decide⟩) s14 = s15 := by
    slot_inst
    by_cases empty : Vacant s
    · have eq := vacant.mp empty
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg32,
        State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, BitVec.add_assoc, empty, eq]
    · have nz : used ≠ 0#32 := fun eq => empty (vacant.mpr eq)
      have nzWide : used.setWidth 64 ≠ 0#64 := fun eq => nz (extends_zero used |>.mp eq)
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg32,
        State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, BitVec.add_assoc, empty,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), nz, nzWide]

  let cleared (v : State) := (v.writeReg64 (.gpr 7) 0).setPC (base + 64)
  have clearAt (v : State) (pc : v.pc = base + 60) :
      p.evalInst (instructionsAt ⟨15, by decide⟩) v = cleared v := by
    slot_inst
    rw [clear]
    simp [cleared, State.advancePC, State.setPC, State.writeReg64, pc, BitVec.add_assoc]
  let ready :=
    if InRange s then
      if Current s then
        if Vacant s then cleared s15 else s15
      else cleared s13
    else cleared s5
  let postStore := (ready.setMem (s.mem.write64 output dst)).setPC (base + 68)
  let status := (postStore.writeReg64 (.gpr 0) 0).setPC (base + 72)
  let t := status.setPC target
  have readyPC : ready.pc = base + 64 := by
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [ready, cleared, s15, s13, s5, State.setPC, State.writeReg64, inside, same, empty]
  have desiredEq :
      dst = (if InRange s then if Current s then if Vacant s then 0 else offset else 0 else 0) := by
    change (if InRange s then
        if Current s ∧ ¬ Vacant s then some offset else none
      else none).getD 0 = _
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [inside, same, empty]
  have readyState :
      ready.mem = s.mem ∧ ready.status = .Running ∧
      ready.readReg64 (.gpr 5) = output ∧ ready.readReg64 (.gpr 7) = dst := by
    rw [desiredEq]
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp only [ready, inside, same, empty, ↓reduceIte] <;>
      simp [cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.setPC, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
        e.running, output]
  have step16 : p.evalInst (instructionsAt ⟨16, by decide⟩) ready = postStore := by
    slot_inst
    have write : ready.mem.canWrite (ready.readReg64 (.gpr 5)) 8 = true := by
      rw [readyState.1, readyState.2.2.1]
      exact e.outputWritable
    rw [storeWord _ _ _ _ write]
    rw [readyState.1, readyState.2.2.1, readyState.2.2.2]
    simp [postStore, readyPC, State.setPC, State.setMem, State.advancePC, BitVec.add_assoc]
  have step17 : p.evalInst (instructionsAt ⟨17, by decide⟩) postStore = status := by
    slot_inst
    rw [clear]
    simp [postStore, status, State.setPC, State.setMem, State.advancePC, State.writeReg64, BitVec.add_assoc]
  have step18 : p.evalInst (instructionsAt ⟨18, by decide⟩) status = t := by
    slot_inst
    change status.setPC (status.readReg64 (.gpr 30)) = t
    congr 1
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8,
        s7, s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, inside, same, empty, target]
  have loadedOutput := write_preserves_image base s.mem output dst e.loaded e.outputCode
  have suffix := retire ⟨16, by decide⟩ (readyState.1 ▸ e.loaded) readyPC readyState.2.1 step16
    (retire ⟨17, by decide⟩ loadedOutput rfl
      (show postStore.status = .Running from readyState.2.1) step17
      (retire ⟨18, by decide⟩ loadedOutput rfl (show status.status = .Running from readyState.2.1)
        step18 (.done t)))
  have execution : ∃ trace, Fetched p s trace t ∧
      trace = (executionPath s).map (expectedObservation base s) := by
    by_cases inside : InRange s
    · by_cases same : Current s
      · by_cases empty : Vacant s
        ·
          have tail := suffix
          have readyAt : ready = cleared s15 := by
            simp [ready, inside, same, empty]
          rw [readyAt] at tail
          have endPC : s15.pc = base + 60#64 := by simp [s15, State.setPC, inside, same, empty]
          have rest := retire (s := s15) ⟨15, by decide⟩ e.loaded endPC e.running (clearAt s15 endPC) tail
          have rest := retire (s := s14) ⟨14, by decide⟩ e.loaded rfl e.running step14 rest
          have rest := retire (s := s13) ⟨13, by decide⟩ e.loaded (by simp [s13, State.setPC, same]) e.running (step13 inside same) rest
          have rest := retire (s := s12) ⟨12, by decide⟩ e.loaded rfl e.running step12 rest
          have rest := retire (s := s11) ⟨11, by decide⟩ e.loaded rfl e.running step11 rest
          have rest := retire (s := s10) ⟨10, by decide⟩ e.loaded rfl e.running (step10 inside) rest
          have rest := retire (s := s9) ⟨9, by decide⟩ e.loaded rfl e.running step9 rest
          have rest := retire (s := s8) ⟨8, by decide⟩ e.loaded rfl e.running step8 rest
          have rest := retire (s := s7) ⟨7, by decide⟩ e.loaded rfl e.running step7 rest
          have rest := retire (s := s6) ⟨6, by decide⟩ e.loaded rfl e.running step6 rest
          have rest := retire (s := s5) ⟨5, by decide⟩ e.loaded (by simp [s5, State.setPC, inside]) e.running (step5 inside) rest
          have rest := retire (s := s4) ⟨4, by decide⟩ e.loaded rfl e.running step4 rest
          have rest := retire (s := s3) ⟨3, by decide⟩ e.loaded rfl e.running step3 rest
          have rest := retire (s := s2) ⟨2, by decide⟩ e.loaded rfl e.running step2 rest
          have rest := retire (s := s1) ⟨1, by decide⟩ e.loaded rfl e.running step1 rest
          have rest := retire (s := s) ⟨0, by decide⟩ e.loaded (by simpa using e.pc) e.running step0 rest
          refine ⟨_, rest, ?_⟩
          simp [executionPath, expectedObservation, observe, instructionsAt, instructions, MemWidth.bytes,
            postStore, status, readyAt, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
            s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
            State.readReg64, RegFile.read, RegFile.write, e.pc, e.running, output, address,
            inside, same, empty] <;> (repeat' constructor)
        ·
          have tail := suffix
          have readyAt : ready = s15 := by
            simp [ready, inside, same, empty]
          rw [readyAt] at tail
          have rest := tail
          have rest := retire (s := s14) ⟨14, by decide⟩ e.loaded rfl e.running step14 rest
          have rest := retire (s := s13) ⟨13, by decide⟩ e.loaded (by simp [s13, State.setPC, same]) e.running (step13 inside same) rest
          have rest := retire (s := s12) ⟨12, by decide⟩ e.loaded rfl e.running step12 rest
          have rest := retire (s := s11) ⟨11, by decide⟩ e.loaded rfl e.running step11 rest
          have rest := retire (s := s10) ⟨10, by decide⟩ e.loaded rfl e.running (step10 inside) rest
          have rest := retire (s := s9) ⟨9, by decide⟩ e.loaded rfl e.running step9 rest
          have rest := retire (s := s8) ⟨8, by decide⟩ e.loaded rfl e.running step8 rest
          have rest := retire (s := s7) ⟨7, by decide⟩ e.loaded rfl e.running step7 rest
          have rest := retire (s := s6) ⟨6, by decide⟩ e.loaded rfl e.running step6 rest
          have rest := retire (s := s5) ⟨5, by decide⟩ e.loaded (by simp [s5, State.setPC, inside]) e.running (step5 inside) rest
          have rest := retire (s := s4) ⟨4, by decide⟩ e.loaded rfl e.running step4 rest
          have rest := retire (s := s3) ⟨3, by decide⟩ e.loaded rfl e.running step3 rest
          have rest := retire (s := s2) ⟨2, by decide⟩ e.loaded rfl e.running step2 rest
          have rest := retire (s := s1) ⟨1, by decide⟩ e.loaded rfl e.running step1 rest
          have rest := retire (s := s) ⟨0, by decide⟩ e.loaded (by simpa using e.pc) e.running step0 rest
          refine ⟨_, rest, ?_⟩
          simp [executionPath, expectedObservation, observe, instructionsAt, instructions, MemWidth.bytes,
            postStore, status, readyAt, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
            s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
            State.readReg64, RegFile.read, RegFile.write, e.pc, e.running, output, address,
            inside, same, empty] <;> (repeat' constructor)
      ·
        have tail := suffix
        have readyAt : ready = cleared s13 := by
          simp [ready, inside, same]
        rw [readyAt] at tail
        have endPC : s13.pc = base + 60#64 := by simp [s13, State.setPC, inside, same]
        have rest := retire (s := s13) ⟨15, by decide⟩ e.loaded endPC e.running (clearAt s13 endPC) tail
        have rest := retire (s := s12) ⟨12, by decide⟩ e.loaded rfl e.running step12 rest
        have rest := retire (s := s11) ⟨11, by decide⟩ e.loaded rfl e.running step11 rest
        have rest := retire (s := s10) ⟨10, by decide⟩ e.loaded rfl e.running (step10 inside) rest
        have rest := retire (s := s9) ⟨9, by decide⟩ e.loaded rfl e.running step9 rest
        have rest := retire (s := s8) ⟨8, by decide⟩ e.loaded rfl e.running step8 rest
        have rest := retire (s := s7) ⟨7, by decide⟩ e.loaded rfl e.running step7 rest
        have rest := retire (s := s6) ⟨6, by decide⟩ e.loaded rfl e.running step6 rest
        have rest := retire (s := s5) ⟨5, by decide⟩ e.loaded (by simp [s5, State.setPC, inside]) e.running (step5 inside) rest
        have rest := retire (s := s4) ⟨4, by decide⟩ e.loaded rfl e.running step4 rest
        have rest := retire (s := s3) ⟨3, by decide⟩ e.loaded rfl e.running step3 rest
        have rest := retire (s := s2) ⟨2, by decide⟩ e.loaded rfl e.running step2 rest
        have rest := retire (s := s1) ⟨1, by decide⟩ e.loaded rfl e.running step1 rest
        have rest := retire (s := s) ⟨0, by decide⟩ e.loaded (by simpa using e.pc) e.running step0 rest
        refine ⟨_, rest, ?_⟩
        simp [executionPath, expectedObservation, observe, instructionsAt, instructions, MemWidth.bytes,
            postStore, status, readyAt, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
            s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
            State.readReg64, RegFile.read, RegFile.write, e.pc, e.running, output, address,
            inside, same] <;> (repeat' constructor)
    ·
      have tail := suffix
      have readyAt : ready = cleared s5 := by
        simp [ready, inside]
      rw [readyAt] at tail
      have endPC : s5.pc = base + 60#64 := by simp [s5, State.setPC, inside]
      have rest := retire (s := s5) ⟨15, by decide⟩ e.loaded endPC e.running (clearAt s5 endPC) tail
      have rest := retire (s := s4) ⟨4, by decide⟩ e.loaded rfl e.running step4 rest
      have rest := retire (s := s3) ⟨3, by decide⟩ e.loaded rfl e.running step3 rest
      have rest := retire (s := s2) ⟨2, by decide⟩ e.loaded rfl e.running step2 rest
      have rest := retire (s := s1) ⟨1, by decide⟩ e.loaded rfl e.running step1 rest
      have rest := retire (s := s) ⟨0, by decide⟩ e.loaded (by simpa using e.pc) e.running step0 rest
      refine ⟨_, rest, ?_⟩
      simp [executionPath, expectedObservation, observe, instructionsAt, instructions, MemWidth.bytes,
            postStore, status, readyAt, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
            s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
            State.readReg64, RegFile.read, RegFile.write, e.pc, e.running, output, address,
            inside] <;> (repeat' constructor)

  obtain ⟨trace, fetched, traceEq⟩ := execution
  refine ⟨trace, t, fetched, traceEq, ?_, ?_, ?_, rfl, rfl, rfl, ?_, readyState.2.1, ?_⟩
  · by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [t, status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        inside, same, empty]
  · by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [t, status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        inside, same, empty]
  · by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [t, status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        inside, same, empty]
  · by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [t, status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        inside, same, empty]
  · intro i h0 h3 h6 h7 h8
    change i ≠ 0#5 at h0
    change i ≠ 3#5 at h3
    change i ≠ 6#5 at h6
    change i ≠ 7#5 at h7
    change i ≠ 8#5 at h8
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [t, status, postStore, ready, cleared, s15, s14, s13, s12, s11, s10, s9, s8, s7,
        s6, s5, s4, s3, s2, s1, State.setPC, State.setMem, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, inside, same, empty, h0, h3, h6, h7, h8]

theorem runPreserving : ∀ base s, Entry base s →
    ∃ trace t, Fetched (program base) s trace t ∧ trace = expectedTrace base s ∧
      t.vregs = s.vregs ∧ ReturnEffects s t := by
  intro base s e
  obtain ⟨tr,t,r,h,v,_,_,post⟩ := runWithSystem base s e
  exact ⟨tr,t,r,h,v,post⟩

theorem run : RunExpected := by
  intro base s e
  obtain ⟨tr,t,r,h,_,post⟩ := runPreserving base s e
  exact ⟨tr,t,r,h,post⟩

theorem fetched_unique {base : Word} {s a b : State} {left right : List Observation}
    (ha : Fetched (program base) s left a) (hb : Fetched (program base) s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

theorem complete : CompleteExpected := by
  intro base s admitted
  obtain ⟨expected, result, fetched, rfl, effects⟩ := run base s admitted
  have len : (expectedTrace base s).length = (executionPath s).length := List.length_map _
  refine ⟨⟨result, len, fetched⟩, ?_⟩
  intro trace t actual
  obtain ⟨rfl, rfl⟩ := fetched_unique fetched actual.2 (len.trans actual.1.symm)
  exact ⟨rfl, effects⟩

end Quic.Slot.ARM64
