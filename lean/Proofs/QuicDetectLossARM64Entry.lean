import Proofs.QuicDetectLossARM64Scan

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Appendix A.10 first clears the selected loss timer, then skips scanning
when the selected packet number space has no largest acknowledgment. -/
theorem reset_selected_timer (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 20)
    (timerWritable : s.mem.canWrite (value s 0#5 + 56) 8 = true)
    (largestReadable : s.mem.canRead (value s 0#5 + 16) 8 = true)
    (codeSeparate : Separated base (4 * words.length) (value s 0#5 + 56) 8) :
    let selected := value s 0#5
    let largest := s.mem.read64 (selected + 16)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 20) 4, .fetch (addr base 21) 4,
        .fetch (addr base 22) 4, .write (selected + 56) 8,
        .fetch (addr base 23) 4, .read (selected + 16) 8,
        .fetch (addr base 24) 4, .fetch (addr base 25) 4] t ∧
      t.pc = addr base (if largest = unset then 141 else 26) ∧
      t.mem = s.mem.write64 (selected + 56) unset ∧ HasImage base t.mem ∧
      t.sp = s.sp ∧ t.status = .Running ∧ value t 21#5 = selected ∧ value t 25#5 = largest ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 21#5 → r ≠ 25#5 → value t r = value s r := by
  let selected := value s 0#5
  let largest := s.mem.read64 (selected + 16)
  let memory := s.mem.write64 (selected + 56) unset
  let flags := (AddWithCarry64 largest 1 false).2
  let move := Instr.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0
  let sentinel := Instr.moveWide .W64 .MOVN (.gpr 9) 0 0
  let store := Instr.str .X64 (.gpr 9) (.Offset (.gpr 21) 56)
  let load := Instr.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 21) 16)
  let test := Instr.addSubImm .W64 .ADDS .xzr (.gpr 25) 1 false
  let branch := Instr.bCond .EQ 464
  let a := atPC base 21 (set s 21 selected)
  let b := atPC base 22 (set a 9 unset)
  let c := atPC base 23 (b.setMem memory)
  let d := atPC base 24 (set c 25 largest)
  let e := atPC base 25 (d.setPState flags)
  let t := atPC base (if largest = unset then 141 else 26) e
  have image' : HasImage base memory := stableImage base (selected + 56) s.mem unset image codeSeparate
  have separated : Separated (selected + 16) 8 (selected + 56) 8 :=
    frameWordsSeparated selected 16 56 (by decide) (by decide) (by decide)
  obtain ⟨readable, _, word⟩ := wordStable s.mem (selected + 56) (selected + 16) unset separated
  have e0 : (program base).evalInst move s = a := by
    simp [move, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, selected, value, atPC, addr, set, State.setPC,
      State.advancePC, State.writeReg64, State.readReg64, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst sentinel a = b := by
    simp [sentinel, Program.evalInst, execInstWithSvc, a, b, atPC, addr, set, unset,
      State.setPC, State.advancePC, State.writeReg64, State.writeReg, instructionAddress,
      BitVec.add_assoc]
  have slot : value b 21#5 = selected := by
    simp [b, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have sent : value b 9#5 = unset := by
    simp [b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e2 : (program base).evalInst store b = c := by
    change (if !(b.mem.canWrite (value b 21#5 + 56) 8) then _ else _) = _
    rw [slot, show b.mem.canWrite (selected + 56) 8 = true from timerWritable]
    change (b.setMem (b.mem.write64 (value b 21#5 + 56) (value b 9#5))).advancePC = c
    rw [slot, sent]
    simp [c, b, a, atPC, addr, set, memory, State.setMem, State.setPC, State.advancePC,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have cSlot : value c 21#5 = selected := slot
  have allowed : c.mem.canRead (value c 21#5 + 16) 8 = true := by
    rw [cSlot]
    exact readable.trans largestReadable
  have e3 : (program base).evalInst load c = d := by
    rw [show (program base).evalInst load c = _ from loadAt base c 25 21#5 16 allowed, cSlot]
    have lm : c.mem.read64 (selected + 16) = largest := word
    rw [lm]
    simp [d, c, atPC, addr, set, State.setMem, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have loaded : value d 25#5 = largest := by
    simp [d, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e4 : (program base).evalInst test d = e := by
    have effect : (program base).evalInst test d =
        (d.setPState (AddWithCarry64 (value d 25#5) 1 false).2).advancePC := by
      simp [test, Program.evalInst, execInstWithSvc, evalAddSub, value, State.readReg,
        State.writeReg, State.writeReg64]
    rw [effect, loaded]
    simp [e, d, flags, atPC, addr, set, State.setPC, State.setPState, State.advancePC,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have zero : flags.z = (largest == unset) := by
    change ((AddWithCarry64 largest 1 false).1 == 0#64) = _
    rw [noCarryAdd]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, unset]
    bv_omega
  have e5 : (program base).evalInst branch e = t := by
    change (if flags.z then e.setPC (e.pc + 464) else e.advancePC) = t
    rw [zero]
    by_cases missing : largest = unset
    · rw [show (largest == unset) = true from beq_iff_eq.mpr missing]
      simp [t, e, missing, atPC, addr, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    · rw [show (largest == unset) = false from beq_eq_false_iff_ne.mpr missing]
      simp [t, e, missing, atPC, addr, State.setPC, State.setPState, State.advancePC,
        instructionAddress, BitVec.add_assoc]
  have last := stepAt base e t t ⟨25, by decide⟩ branch image' running rfl
    (by decide +kernel) e5 (.done t)
  have fourth := stepAt base d e t ⟨24, by decide⟩ test image' running rfl
    (by decide +kernel) e4 last
  have third := stepAt base c d t ⟨23, by decide⟩ load image' running rfl
    (by decide +kernel) e3 fourth
  have second := stepAt base b c t ⟨22, by decide⟩ store image running rfl
    (by decide +kernel) e2 third
  have first := stepAt base a b t ⟨21, by decide⟩ sentinel image running rfl
    (by decide +kernel) e1 second
  have path := stepAt base s a t ⟨20, by decide⟩ move image running pc
    (by decide +kernel) e0 first
  refine ⟨t, ?_, rfl, rfl, image', rfl, running, ?_, loaded, ?_⟩
  · simpa only [observe, move, sentinel, store, load, test, branch, pc,
      show a.pc = addr base 21 from rfl, show b.pc = addr base 22 from rfl,
      show c.pc = addr base 23 from rfl, show d.pc = addr base 24 from rfl, show e.pc = addr base 25 from rfl,
      show b.readReg64 (.gpr 21) = selected from slot, show c.readReg64 (.gpr 21) = selected from cSlot] using path
  · simp [t, e, d, c, b, a, atPC, set, value, State.setPC, State.setPState, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, selected]
  · intro r h9 h21 h25
    simp [t, e, d, c, b, a, atPC, set, value, State.setPC, State.setPState, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h9, h21, h25]

/-- The mandatory request is read from its two fixed words. Out-of-range
packet spaces branch directly to the invalid-argument status path. -/
theorem request_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 7)
    (requestConn : s.mem.canRead (value s 1#5) 8 = true)
    (requestSpace : s.mem.canRead (value s 1#5 + 8) 8 = true) :
    let conn := s.mem.read64 (value s 1#5)
    let space := s.mem.read64 (value s 1#5 + 8)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 7) 4, .fetch (addr base 8) 4, .read (value s 1#5) 8,
        .fetch (addr base 9) 4, .fetch (addr base 10) 4, .read (value s 1#5 + 8) 8,
        .fetch (addr base 11) 4, .fetch (addr base 12) 4] t ∧
      t.pc = addr base (if 2 < space.toNat then 143 else 13) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 27#5 = value s 0#5 ∧ value t 19#5 = value s 0#5 + conn ∧ value t 20#5 = space ∧
      ∀ r : BitVec 5, r ≠ 27#5 → r ≠ 19#5 → r ≠ 20#5 → value t r = value s r := by
  let conn := s.mem.read64 (value s 1#5)
  let space := s.mem.read64 (value s 1#5 + 8)
  let flags := (AddWithCarry64 space (~~~2#64) true).2
  let copyState := Instr.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0
  let offset := Instr.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)
  let relative := Instr.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0
  let loadSpace := Instr.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 8)
  let check := Instr.addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false
  let branch := Instr.bCond .HI 524
  let a := atPC base 8 (set s 27 (value s 0#5))
  let b := atPC base 9 (set a 19 conn)
  let c := atPC base 10 (set b 19 (value s 0#5 + conn))
  let d := atPC base 11 (set c 20 space)
  let e := atPC base 12 (d.setPState flags)
  let t := atPC base (if 2 < space.toNat then 143 else 13) e
  have e0 : (program base).evalInst copyState s = a := by
    simp [copyState, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, value, atPC, addr, set, State.setPC,
      State.advancePC, State.writeReg64, State.readReg64, pc, instructionAddress, BitVec.add_assoc]
  have reqA : value a 1#5 = value s 1#5 := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have reqC : value c 1#5 = value s 1#5 := by
    simp [c, b, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e1 : (program base).evalInst offset a = b := by
    have permitted : a.mem.canRead (value a 1#5 + 0) 8 = true := by rw [reqA]; simpa using requestConn
    rw [show (program base).evalInst offset a = _ from loadAt base a 19 1#5 0 permitted, reqA]
    simp [b, a, conn, atPC, addr, set, State.setPC, State.advancePC,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst relative b = c := by
    have baseReg : value b 27#5 = value s 0#5 := by
      simp [b, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have word : value b 19#5 = conn := by
      simp [b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have effect : (program base).evalInst relative b = (set b 19 (value b 27#5 + value b 19#5)).advancePC := by
      simp [relative, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, State.writeReg64, set, value, noCarryAdd]
    rw [effect, baseReg, word]
    simp [c, b, atPC, addr, set, State.setPC, State.advancePC,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst loadSpace c = d := by
    have permitted : c.mem.canRead (value c 1#5 + 8) 8 = true := by rw [reqC]; exact requestSpace
    rw [show (program base).evalInst loadSpace c = _ from loadAt base c 20 1#5 8 permitted, reqC]
    simp [d, c, b, a, space, atPC, addr, set, State.setPC, State.advancePC,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have loaded : value d 20#5 = space := by
    simp [d, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e4 : (program base).evalInst check d = e := by
    have effect : (program base).evalInst check d =
        (d.setPState (AddWithCarry64 (value d 20#5) (~~~2#64) true).2).advancePC := by
      simp [check, Program.evalInst, execInstWithSvc, evalAddSub, value, State.readReg,
        State.writeReg, State.writeReg64]
    rw [effect, loaded]
    simp [e, d, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have choice : ConditionHolds .HI flags = decide (2 < space.toNat) := unsignedHi space 2
  have e5 : (program base).evalInst branch e = t := by
    change (if ConditionHolds .HI flags then e.setPC (e.pc + 524) else e.advancePC) = t
    rw [choice]
    by_cases invalid : 2 < space.toNat
    · rw [decide_eq_true invalid]
      simp [t, e, invalid, atPC, addr, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    · rw [decide_eq_false invalid]
      simp [t, e, invalid, atPC, addr, State.setPC, State.setPState, State.advancePC,
        instructionAddress, BitVec.add_assoc]
  have last := stepAt base e t t ⟨12, by decide⟩ branch image running rfl (by decide +kernel) e5 (.done t)
  have next4 := stepAt base d e t ⟨11, by decide⟩ check image running rfl (by decide +kernel) e4 last
  have next3 := stepAt base c d t ⟨10, by decide⟩ loadSpace image running rfl (by decide +kernel) e3 next4
  have next2 := stepAt base b c t ⟨9, by decide⟩ relative image running rfl (by decide +kernel) e2 next3
  have next1 := stepAt base a b t ⟨8, by decide⟩ offset image running rfl (by decide +kernel) e1 next2
  have run := stepAt base s a t ⟨7, by decide⟩ copyState image running pc (by decide +kernel) e0 next1
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, loaded, ?_⟩
  · simpa only [observe, copyState, offset, relative, loadSpace, check, branch, pc, show value s 1#5 + (0 : Word) = value s 1#5 from BitVec.add_zero _,
      List.cons_append, List.nil_append,
      show a.pc = addr base 8 from rfl, show b.pc = addr base 9 from rfl,
      show c.pc = addr base 10 from rfl, show d.pc = addr base 11 from rfl, show e.pc = addr base 12 from rfl,
      show a.readReg64 (.gpr 1) = value s 1#5 from reqA, show c.readReg64 (.gpr 1) = value s 1#5 from reqC]
      using run
  all_goals
    try (intro r x y z)
    simp [t, e, d, c, b, a, conn, atPC, set, value, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, *]

end Quic.DetectLoss.ARM64
