import Proofs.QuicDetectLossARM64Scan

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

private theorem moveEffect (base : Word) (s : State) (dst src : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0) s =
      (set s dst (value s src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, value, set]

private theorem stackAddress (base : Word) (s : State) (dst : BitVec 5) (offset : BitVec 12)
    (reg : dst ≠ 31#5) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr dst) .sp offset false) s =
      (set s dst (s.sp + offset.setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, set, noCarryAdd, reg]

private theorem storeStack (base : Word) (s : State) (r : BitVec 5) (disp : Word)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + disp) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr r) (.Offset .sp disp)) s =
      (s.setMem (s.mem.write64 (s.sp + disp) (value s r))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + disp) 8) then _ else _) = _
  rw [writable]
  rfl

/-- The call into linked record_at uses the connection and two disjoint
private stack words. The return address points exactly at instruction 64. -/
theorem record_at_call (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 58)
    (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 96) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 58) 4, .fetch (addr base 59) 4, .write (s.sp + 96) 8,
        .fetch (addr base 60) 4, .fetch (addr base 61) 4,
        .fetch (addr base 62) 4, .fetch (addr base 63) 4] t ∧
      t.pc = addr base 63 - 2508 ∧ t.mem = s.mem.write64 (s.sp + 96) (value s 24#5) ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 0#5 = value s 19#5 ∧ value t 1#5 = s.sp + 96 ∧ value t 2#5 = s.sp + 104 ∧
      value t 30#5 = addr base 64 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 30#5 → value t r = value s r := by
  let index := value s 24#5
  let memory := s.mem.write64 (s.sp + 96) index
  let a := atPC base 59 (set s 0 index)
  let b := atPC base 60 (a.setMem memory)
  let c := atPC base 61 (set b 0 (value s 19#5))
  let d := atPC base 62 (set c 1 (s.sp + 96))
  let e := atPC base 63 (set d 2 (s.sp + 104))
  let t := (set e 30 (addr base 64)).setPC (addr base 63 - 2508)
  let stageIndex := Instr.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0
  let storeIndex := Instr.str .X64 (.gpr 0) (.Offset .sp 96)
  let connection := Instr.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0
  let inputPointer := Instr.addSubImm .W64 .ADD (.gpr 1) .sp 96 false
  let outputPointer := Instr.addSubImm .W64 .ADD (.gpr 2) .sp 104 false
  let call := Instr.bl (-2508)
  have image' : HasImage base memory :=
    stableImage base (s.sp + 96) s.mem index image (stackWordSeparated base s.sp 96 frame (by decide))
  have e0 : (program base).evalInst stageIndex s = a := by
    rw [show (program base).evalInst stageIndex s = _ from moveEffect base s 0 24#5]
    simp [a, atPC, addr, set, index, State.setPC, State.writeReg64, State.advancePC,
      pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst storeIndex a = b := by
    have aIndex : value a 0#5 = index := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [show (program base).evalInst storeIndex a = _ from storeStack base a 0#5 96 aligned writable, aIndex]
    simp [b, a, atPC, addr, set, memory, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst connection b = c := by
    have conn : value b 19#5 = value s 19#5 := by
      simp [b, a, atPC, set, value, State.setPC, State.setMem, State.writeReg64, State.readReg64,
        RegFile.write, RegFile.read]
    rw [show (program base).evalInst connection b = _ from moveEffect base b 0 19#5, conn]
    simp [c, b, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst inputPointer c = d := by
    rw [show (program base).evalInst inputPointer c = _ from stackAddress base c 1 96 (by decide)]
    simp [d, c, b, a, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst outputPointer d = e := by
    rw [show (program base).evalInst outputPointer d = _ from stackAddress base d 2 104 (by decide)]
    simp [e, d, c, b, a, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e5 : (program base).evalInst call e = t := by
    change ((e.writeReg64 .lr (e.pc + 4)).setPC (e.pc + (-2508))) = _
    have target : addr base 63 + (-2508) = addr base 63 - 2508 := by bv_omega
    have next : addr base 63 + 4 = addr base 64 := by simp [addr, instructionAddress, BitVec.add_assoc]
    rw [show e.pc = addr base 63 from rfl, target, next]
    rfl
  have call := stepAt base e t t ⟨63, by decide⟩ call image' running rfl
    (by decide +kernel) e5 (.done t)
  have out := stepAt base d e t ⟨62, by decide⟩ outputPointer image' running rfl
    (by decide +kernel) e4 call
  have inp := stepAt base c d t ⟨61, by decide⟩ inputPointer image' running rfl
    (by decide +kernel) e3 out
  have conn := stepAt base b c t ⟨60, by decide⟩ connection image' running rfl
    (by decide +kernel) e2 inp
  have store := stepAt base a b t ⟨59, by decide⟩ storeIndex image running rfl
    (by decide +kernel) e1 conn
  have run := stepAt base s a t ⟨58, by decide⟩ stageIndex image running pc
    (by decide +kernel) e0 store
  refine ⟨t, ?_, rfl, rfl, rfl, running, image', ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [observe, stageIndex, storeIndex, connection, inputPointer, outputPointer, pc,
      show a.pc = addr base 59 from rfl, show a.readReg64 .sp = s.sp from rfl,
      show b.pc = addr base 60 from rfl, show c.pc = addr base 61 from rfl,
      show d.pc = addr base 62 from rfl, show e.pc = addr base 63 from rfl] using run
  all_goals
    try (intro r zero one two lr)
    simp [t, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, *]

/-- The linked record lookup continuation reads the returned relative
offset and turns it into a state-owned record address. -/
theorem record_at_resume (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 64) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 104) 8 = true)
    (addressFits : (value s 27#5).toNat + (s.mem.read64 (s.sp + 104)).toNat < 2^64)
    (indexFits : (value s 24#5).toNat + 1 < 2^64) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 64) 4, .read (s.sp + 104) 8,
        .fetch (addr base 65) 4, .fetch (addr base 66) 4] t ∧
      t.pc = addr base 67 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (value t 0#5).toNat = (value s 27#5).toNat + (s.mem.read64 (s.sp + 104)).toNat ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 24#5 → value t r = value s r := by
  let offset := s.mem.read64 (s.sp + 104)
  let load := Instr.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)
  let compute := Instr.addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0
  let a := atPC base 65 (set s 0 offset)
  let address := value s 27#5 + offset
  let b := atPC base 66 (set a 0 address)
  have e0 : (program base).evalInst load s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 104) 8) then _ else _) = _
    rw [readable]
    simp [a, atPC, addr, set, offset, State.setPC, State.advancePC, State.writeReg64, State.writeReg, State.readReg64, Memory.readSized,
      pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst compute a = b := by
    have baseReg : value a 27#5 = value s 27#5 := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have word : value a 0#5 = offset := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have effect : (program base).evalInst compute a = (set a 0 (value a 27#5 + value a 0#5)).advancePC := by
      simp [compute, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, State.writeReg64, set, value, noCarryAdd]
    rw [effect, baseReg, word]
    simp [a, b, address, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have oldReg (r : BitVec 5) (other : r ≠ 0#5) : value b r = value s r := by
    simp [a, b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write,
      RegFile.read, other]
  have fits : (value b 24#5).toNat + 1 < 2^64 := by rw [oldReg 24#5 (by decide)]; exact indexFits
  obtain ⟨t, tail, next, mem, sp, live, index, regs⟩ := advance_ring_index base b image running rfl fits
  have stage := stepAt base a b t ⟨65, by decide⟩ compute image running rfl
    (by decide +kernel) e1 tail
  have run := stepAt base s a t ⟨64, by decide⟩ load image running pc (by decide +kernel) e0 stage
  refine ⟨t, ?_, next, mem, sp, live, ?_, ?_, ?_⟩
  · simpa only [observe, load, compute, pc, show a.pc = addr base 65 from rfl,
      show s.readReg64 .sp = s.sp from rfl] using run
  · rw [regs 0#5 (by decide)]
    have computed : value b 0#5 = address := by
      simp [b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [computed, show address = value s 27#5 + offset from rfl, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt addressFits
  · rw [oldReg 24#5 (by decide)] at index
    exact index
  · intro r h0 h24
    exact (regs r h24).trans (oldReg r h0)

/-- Pass the selected space index by pointer to the linked space helper and
reserve a separate pointer-sized result in the detector's frame. -/
theorem space_lookup_call (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 13) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 112) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 13) 4, .fetch (addr base 14) 4, .write (s.sp + 112) 8,
        .fetch (addr base 15) 4, .fetch (addr base 16) 4, .fetch (addr base 17) 4] t ∧
      t.pc = addr base 17 - 4308 ∧ t.mem = s.mem.write64 (s.sp + 112) (value s 20#5) ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      value t 0#5 = s.sp + 112 ∧ value t 1#5 = s.sp + 120 ∧ value t 30#5 = addr base 18 ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 30#5 → value t r = value s r := by
  let index := value s 20#5
  let memory := s.mem.write64 (s.sp + 112) index
  let a := atPC base 14 (set s 1 index)
  let b := atPC base 15 (a.setMem memory)
  let c := atPC base 16 (set b 0 (s.sp + 112))
  let d := atPC base 17 (set c 1 (s.sp + 120))
  let t := (set d 30 (addr base 18)).setPC (addr base 17 - 4308)
  let copy := Instr.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0
  let store := Instr.str .X64 (.gpr 1) (.Offset .sp 112)
  let input := Instr.addSubImm .W64 .ADD (.gpr 0) .sp 112 false
  let output := Instr.addSubImm .W64 .ADD (.gpr 1) .sp 120 false
  let call := Instr.bl (-4308)
  have image' : HasImage base memory :=
    stableImage base (s.sp + 112) s.mem index image (stackWordSeparated base s.sp 112 frame (by decide))
  have e0 : (program base).evalInst copy s = a := by
    rw [show (program base).evalInst copy s = _ from moveEffect base s 1 20#5]
    simp [a, atPC, addr, set, index, State.setPC, State.writeReg64, State.advancePC,
      pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst store a = b := by
    have aIndex : value a 1#5 = index := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [show (program base).evalInst store a = _ from storeStack base a 1#5 112 aligned writable, aIndex]
    simp [b, a, atPC, addr, set, memory, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst input b = c := by
    rw [show (program base).evalInst input b = _ from stackAddress base b 0 112 (by decide)]
    simp [c, b, a, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst output c = d := by
    rw [show (program base).evalInst output c = _ from stackAddress base c 1 120 (by decide)]
    simp [d, c, b, a, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst call d = t := by
    change ((d.writeReg64 .lr (d.pc + 4)).setPC (d.pc + (-4308))) = _
    have target : addr base 17 + (-4308) = addr base 17 - 4308 := by bv_omega
    have next : addr base 17 + 4 = addr base 18 := by simp [addr, instructionAddress, BitVec.add_assoc]
    rw [show d.pc = addr base 17 from rfl, target, next]
    rfl
  have tail := stepAt base d t t ⟨17, by decide⟩ call image' running rfl
    (by decide +kernel) e4 (.done t)
  have next3 := stepAt base c d t ⟨16, by decide⟩ output image' running rfl
    (by decide +kernel) e3 tail
  have next2 := stepAt base b c t ⟨15, by decide⟩ input image' running rfl
    (by decide +kernel) e2 next3
  have next1 := stepAt base a b t ⟨14, by decide⟩ store image running rfl
    (by decide +kernel) e1 next2
  have run := stepAt base s a t ⟨13, by decide⟩ copy image running pc
    (by decide +kernel) e0 next1
  refine ⟨t, ?_, rfl, rfl, rfl, running, image', ?_, ?_, ?_, ?_⟩
  · simpa only [observe, copy, store, input, output, pc,
      show a.pc = addr base 14 from rfl, show a.readReg64 .sp = s.sp from rfl,
      show b.pc = addr base 15 from rfl, show c.pc = addr base 16 from rfl,
      show d.pc = addr base 17 from rfl] using run
  all_goals
    try (intro r zero one lr)
    simp [t, d, c, b, a, atPC, set, value, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, *]

/-- The linked space lookup continuation loads the connection-relative
space offset and forms the exact selected-space address. -/
theorem space_lookup_resume (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 18) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 120) 8 = true)
    (addressFits : (value s 19#5).toNat + (s.mem.read64 (s.sp + 120)).toNat < 2^64) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 18) 4, .read (s.sp + 120) 8, .fetch (addr base 19) 4] t ∧
      t.pc = addr base 20 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (value t 0#5).toNat = (value s 19#5).toNat + (s.mem.read64 (s.sp + 120)).toNat ∧
      ∀ r : BitVec 5, r ≠ 0#5 → value t r = value s r := by
  let offset := s.mem.read64 (s.sp + 120)
  let load := Instr.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)
  let compute := Instr.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0
  let a := atPC base 19 (set s 0 offset)
  let address := value s 19#5 + offset
  let t := atPC base 20 (set a 0 address)
  have e0 : (program base).evalInst load s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 120) 8) then _ else _) = _
    rw [readable]
    simp [a, atPC, addr, set, offset, State.setPC, State.advancePC, State.writeReg64, State.writeReg,
      State.readReg64, Memory.readSized, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst compute a = t := by
    have baseReg : value a 19#5 = value s 19#5 := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have word : value a 0#5 = offset := by
      simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have effect : (program base).evalInst compute a = (set a 0 (value a 19#5 + value a 0#5)).advancePC := by
      simp [compute, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, State.writeReg64, set, value, noCarryAdd]
    rw [effect, baseReg, word]
    simp [a, t, address, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have second := stepAt base a t t ⟨19, by decide⟩ compute image running rfl
    (by decide +kernel) e1 (.done t)
  have run := stepAt base s a t ⟨18, by decide⟩ load image running pc (by decide +kernel) e0 second
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_⟩
  · simpa only [observe, load, compute, pc, show a.pc = addr base 19 from rfl,
      show s.readReg64 .sp = s.sp from rfl] using run
  · have computed : value t 0#5 = address := by
      simp [t, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [computed, show address = value s 19#5 + offset from rfl, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt addressFits
  · intro r h
    simp [t, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, h]

end Quic.DetectLoss.ARM64
