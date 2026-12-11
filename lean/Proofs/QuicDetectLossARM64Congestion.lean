import Proofs.QuicDetectLossARM64Exit

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

/-- A nonzero span leads to the actual persistent-congestion entry with the
connection and a readable pointer to the span word. -/
theorem persistent_congestion_call (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 136) (aligned : s.spAligned = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (nonzero : s.mem.read64 (s.sp + 160) ≠ 0#64) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 136) 4, .read (s.sp + 160) 8, .fetch (addr base 137) 4,
       .fetch (addr base 138) 4, .fetch (addr base 139) 4, .fetch (addr base 140) 4] t ∧
      t.pc = addr base 140 + 1376 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 0#5 = value s 19#5 ∧ value t 1#5 = s.sp + 160 ∧ value t 30#5 = addr base 141 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 9#5 → r ≠ 30#5 → value t r = value s r := by
  let span := s.mem.read64 (s.sp + 160)
  let loadSpan := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 160)
  let spanGate := Instr.cbz .W64 false (.gpr 9) 16
  let conn := Instr.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0
  let pointer := Instr.addSubImm .W64 .ADD (.gpr 1) .sp 160 false
  let call := Instr.bl 1376
  let a := atPC base 137 (set s 9 span)
  let b := atPC base 138 a
  let c := atPC base 139 (set b 0 (value s 19#5))
  let d := atPC base 140 (set c 1 (s.sp + 160))
  let t := (set d 30 (addr base 141)).setPC (addr base 140 + 1376)
  have e0 : (program base).evalInst loadSpan s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 160) 8) then _ else _) = _
    rw [readSpan]
    simp [span, a, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64, State.writeReg,
      State.readReg64, Memory.readSized, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst spanGate a = b := by
    have nonzero' : s.mem.read64 (s.sp + 160#64) ≠ 0#64 := nonzero
    simp [spanGate, Program.evalInst, execInstWithSvc, b, a, span, atPC, addr, set, State.setPC,
      State.advancePC, State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      nonzero', instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst conn b = c := by
    simp [conn, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, c, b, a,
      atPC, addr, value, set, State.setPC, State.advancePC, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst pointer c = d := by
    simp [pointer, Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, d, c, b, a, atPC,
      addr, value, set, State.setPC, State.advancePC, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst call d = t := by
    change (d.writeReg64 .lr (d.pc + 4)).setPC (d.pc + 1376) = _
    have resume : addr base 140 + 4 = addr base 141 := by simp [addr, instructionAddress, BitVec.add_assoc]
    rw [show d.pc = addr base 140 from rfl, resume]
    rfl
  have dispatch := stepAt base d t t ⟨140, by decide⟩ call image running rfl
    (by decide +kernel) e4 (.done t)
  have pointerRun := stepAt base c d t ⟨139, by decide⟩ pointer image running rfl (by decide +kernel) e3 dispatch
  have connRun := stepAt base b c t ⟨138, by decide⟩ conn image running rfl (by decide +kernel) e2 pointerRun
  have gateRun := stepAt base a b t ⟨137, by decide⟩ spanGate image running rfl (by decide +kernel) e1 connRun
  have run := stepAt base s a t ⟨136, by decide⟩ loadSpan image running pc (by decide +kernel) e0 gateRun
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, ?_, ?_⟩
  · simpa only [observe, loadSpan, spanGate, conn, pointer, call, pc,
      show a.pc = addr base 137 from rfl, show b.pc = addr base 138 from rfl,
      show c.pc = addr base 139 from rfl, show d.pc = addr base 140 from rfl] using run
  all_goals
    try (intro r h0 h1 h9 h30)
    simp [t, d, c, b, a, atPC, set, value, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, *]

/-- A newly lost in-flight packet with the maximal send timestamp leads
to the actual NewReno loss handler. The event and observation clock are
passed by pointer. -/
theorem congestion_loss_call (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (aligned : s.spAligned = true)
    (writeTime : s.mem.canWrite (s.sp + 96) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (nonzero : value s 26#5 ≠ 0#64) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 130) 4, .fetch (addr base 131) 4, .write (s.sp + 96) 8,
       .fetch (addr base 132) 4, .fetch (addr base 133) 4,
       .fetch (addr base 134) 4, .fetch (addr base 135) 4] t ∧
      t.pc = addr base 135 + 212 ∧ t.mem = s.mem.write64 (s.sp + 96) (value s 26#5) ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 0#5 = value s 19#5 ∧ value t 1#5 = s.sp + 96 ∧
      value t 2#5 = value s 27#5 + 208 ∧ value t 30#5 = addr base 136 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 30#5 → value t r = value s r := by
  let flightGate := Instr.cbz .W64 false (.gpr 26) 24
  let store := Instr.str .X64 (.gpr 26) (.Offset .sp 96)
  let conn := Instr.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0
  let pointer := Instr.addSubImm .W64 .ADD (.gpr 1) .sp 96 false
  let clock := Instr.addSubImm .W64 .ADD (.gpr 2) (.gpr 27) 208 false
  let call := Instr.bl 212
  let m := s.mem.write64 (s.sp + 96) (value s 26#5)
  let a := atPC base 131 s
  let b := atPC base 132 (a.setMem m)
  let c := atPC base 133 (set b 0 (value s 19#5))
  let d := atPC base 134 (set c 1 (s.sp + 96))
  let e := atPC base 135 (set d 2 (value s 27#5 + 208))
  let t := (set e 30 (addr base 136)).setPC (addr base 135 + 212)
  have e0 : (program base).evalInst flightGate s = a := by
    simp [flightGate, Program.evalInst, execInstWithSvc, a, atPC, addr,
      show s.readReg .W64 (.gpr 26#5) ≠ 0#64 from nonzero,
      State.setPC, State.advancePC, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst store a = b := by
    change (if !a.spAligned then _ else _) = _
    rw [show a.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + 96) 8) then _ else _) = _
    rw [writeTime]
    simp [m, a, b, atPC, addr, value, State.readReg64, State.setMem, State.setPC, State.advancePC,
      Memory.writeSized, instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst conn b = c := by
    simp [conn, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, c, b, a,
      atPC, addr, value, set, State.setMem, State.setPC, State.advancePC, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst pointer c = d := by
    simp [pointer, Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, d, c, b, a, atPC,
      addr, value, set, State.setMem, State.setPC, State.advancePC, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst clock d = e := by
    simp [clock, Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, e, d, c, b, a, atPC,
      addr, value, set, State.setMem, State.setPC, State.advancePC, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e5 : (program base).evalInst call e = t := by
    change (e.writeReg64 .lr (e.pc + 4)).setPC (e.pc + 212) = _
    have resume : addr base 135 + 4 = addr base 136 := by simp [addr, instructionAddress, BitVec.add_assoc]
    rw [show e.pc = addr base 135 from rfl, resume]
    rfl
  have imageM : HasImage base m :=
    stableImage base (s.sp + 96) s.mem (value s 26#5) image (stackWordSeparated base s.sp 96 frame (by decide))
  have dispatch := stepAt base e t t ⟨135, by decide⟩ call imageM running rfl (by decide +kernel) e5 (.done t)
  have clockRun := stepAt base d e t ⟨134, by decide⟩ clock imageM running rfl (by decide +kernel) e4 dispatch
  have ptrRun := stepAt base c d t ⟨133, by decide⟩ pointer imageM running rfl (by decide +kernel) e3 clockRun
  have connRun := stepAt base b c t ⟨132, by decide⟩ conn imageM running rfl (by decide +kernel) e2 ptrRun
  have storeRun := stepAt base a b t ⟨131, by decide⟩ store image running rfl (by decide +kernel) e1 connRun
  have run := stepAt base s a t ⟨130, by decide⟩ flightGate image running pc (by decide +kernel) e0 storeRun
  refine ⟨t, ?_, rfl, rfl, rfl, running, imageM, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [observe, flightGate, store, conn, pointer, clock, call, pc,
      show a.pc = addr base 131 from rfl, show b.pc = addr base 132 from rfl,
      show c.pc = addr base 133 from rfl, show d.pc = addr base 134 from rfl,
      show e.pc = addr base 135 from rfl] using run
  all_goals
    try (intro r h0 h1 h2 h30)
    simp [t, e, d, c, b, a, atPC, set, value, State.setMem, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, *]

/-- Skip NewReno when none of the newly lost in-flight packets has a
nonzero timestamp. The persistent-congestion gate still runs. -/
theorem no_newreno_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (noFlight : value s 26#5 = 0#64) :
    Fetched (program base) s [.fetch (addr base 130) 4] (atPC base 136 s) := by
  let gate := Instr.cbz .W64 false (.gpr 26) 24
  have effect : (program base).evalInst gate s = atPC base 136 s := by
    simp [gate, Program.evalInst, execInstWithSvc,
      show s.readReg .W64 (.gpr 26#5) = 0#64 from noFlight,
      pc, atPC, addr, instructionAddress, BitVec.add_assoc]
  have checked := stepAt base s (atPC base 136 s) _ ⟨130, by decide⟩ gate image running pc
    (by decide +kernel) effect (.done _)
  simpa only [observe, gate, pc] using checked

/-- Skip the linked persistent-congestion call for the zero span. -/
theorem no_persistent_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 136) (aligned : s.spAligned = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (zero : s.mem.read64 (s.sp + 160) = 0#64) :
    let t := atPC base 141 (set s 9 0)
    Fetched (program base) s
      [.fetch (addr base 136) 4, .read (s.sp + 160) 8, .fetch (addr base 137) 4] t := by
  let load := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 160)
  let gate := Instr.cbz .W64 false (.gpr 9) 16
  let a := atPC base 137 (set s 9 0)
  let t := atPC base 141 (set s 9 0)
  have first : (program base).evalInst load s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 160) 8) then _ else _) = _
    rw [readSpan]
    change ((set s 9 (s.mem.read64 (s.sp + 160))).advancePC) = _
    rw [zero]
    simp [a, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have last : (program base).evalInst gate a = t := by
    simp [gate, Program.evalInst, execInstWithSvc, a, t, atPC, set, State.setPC,
      State.readReg, State.readReg64, State.writeReg64, State.writeReg, RegFile.write,
      RegFile.read, addr, instructionAddress, BitVec.add_assoc]
  have gateRun := stepAt base a t t ⟨137, by decide⟩ gate image running rfl
    (by decide +kernel) last (.done t)
  have run := stepAt base s a t ⟨136, by decide⟩ load image running pc
    (by decide +kernel) first gateRun
  simpa only [observe, load, gate, pc, show a.pc = addr base 137 from rfl] using run

end Quic.DetectLoss.ARM64
