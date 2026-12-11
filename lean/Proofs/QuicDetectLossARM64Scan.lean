import Proofs.QuicDetectLossARM64Frame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

theorem unsignedHi (left right : Word) :
    ConditionHolds .HI (AddWithCarry64 left (~~~right) true).2 =
      decide (right.toNat < left.toNat) := by
  change ((AddWithCarry64 left (~~~right) true).2.c &&
    !(AddWithCarry64 left (~~~right) true).2.z) = _
  rw [comparisonCarry, comparisonZero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem compareEffect (base : Word) (s : State) (r1 r2 : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr r1) (.gpr r2) .LSL 0) s =
      (s.setPState (AddWithCarry64 (value s r1) (~~~(value s r2)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64, value]

/-- Oversized packet numbers take the linked back-edge before the send time
is read, and the loss classifier receives both exact words otherwise. -/
theorem largest_acknowledged_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 73)
    (pnRead : s.mem.canRead (value s 0#5) 8 = true)
    (sentRead : (s.mem.read64 (value s 0#5)).toNat ≤ (value s 25#5).toNat →
      s.mem.canRead (value s 0#5 + 8) 8 = true) :
    let packet := s.mem.read64 (value s 0#5)
    let largest := value s 25#5
    let skip := largest.toNat < packet.toNat
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 73) 4, .read (value s 0#5) 8, .fetch (addr base 74) 4,
        .fetch (addr base 75) 4] ++
      if skip then [] else [.fetch (addr base 76) 4, .read (value s 0#5 + 8) 8]) t ∧
      t.pc = addr base (if skip then 55 else 77) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ value t 10#5 = packet ∧
      (¬skip → value t 11#5 = s.mem.read64 (value s 0#5 + 8)) ∧
      ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → value t r = value s r := by
  let packet := s.mem.read64 (value s 0#5)
  let largest := value s 25#5
  let flags := (AddWithCarry64 packet (~~~largest) true).2
  let loadPN := Instr.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 0)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 25) .LSL 0
  let branch := Instr.bCond .HI (-80)
  let loadSent := Instr.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 0) 8)
  let a := atPC base 74 (set s 10 packet)
  let b := atPC base 75 (a.setPState flags)
  have load : (program base).evalInst loadPN s = a := by
    have readAt : s.mem.canRead (value s 0#5 + 0) 8 = true := by simpa using pnRead
    rw [show (program base).evalInst loadPN s = _ from loadAt base s 10 0#5 0 readAt]
    simp [a, atPC, addr, set, packet, State.advancePC, State.setPC, State.writeReg64,
      pc, instructionAddress, BitVec.add_assoc]
  have pnA : value a 10#5 = packet := by
    simp [a, set, atPC, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have largestA : value a 25#5 = largest := by
    simp [a, set, atPC, largest, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have cmp : (program base).evalInst compare a = b := by
    rw [show (program base).evalInst compare a = _ from compareEffect base a 10#5 25#5, pnA, largestA]
    simp [a, b, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have start {t : State} {tail : List MachineEvent}
      (next : Fetched (program base) b tail t) :
      Fetched (program base) s
        ([.fetch (addr base 73) 4, .read (value s 0#5) 8, .fetch (addr base 74) 4] ++ tail) t := by
    have second := stepAt base a b t ⟨74, by decide⟩ compare image running rfl
      (by decide +kernel) cmp next
    have run := stepAt base s a t ⟨73, by decide⟩ loadPN image running pc
      (by decide +kernel) load second
    simpa [observe, loadPN, compare, pc, show a.pc = addr base 74 from rfl, value] using run
  have branchCond : ConditionHolds .HI b.pstate = decide (largest.toNat < packet.toNat) :=
    unsignedHi _ _
  by_cases skip : largest.toNat < packet.toNat
  · let t := atPC base 55 b
    have jump : (program base).evalInst branch b = t := by
      change (if ConditionHolds .HI b.pstate then b.setPC (b.pc + (-80)) else b.advancePC) = t
      rw [branchCond, decide_eq_true skip]
      simp [t, atPC, addr, show b.pc = addr base 75 from rfl, State.setPC,
        instructionAddress, BitVec.add_assoc]
    have last := stepAt base b t t ⟨75, by decide⟩ branch image running rfl
      (by decide +kernel) jump (.done t)
    refine ⟨t, ?_, ?_, rfl, rfl, running, pnA, fun no => (no skip).elim, ?_⟩
    · have skipNat : (value s 25#5).toNat < (s.mem.read64 (value s 0#5)).toNat := skip
      simpa only [if_pos skipNat, observe, branch, show b.pc = addr base 75 from rfl, List.append_nil]
        using start last
    · rw [if_pos skip]
      rfl
    · intro r h _
      simp [t, b, a, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, h]
  · let c := atPC base 76 b
    let t := atPC base 77 (set c 11 (s.mem.read64 (value s 0#5 + 8)))
    have stay : (program base).evalInst branch b = c := by
      change (if ConditionHolds .HI b.pstate then b.setPC (b.pc + (-80)) else b.advancePC) = c
      rw [branchCond, decide_eq_false skip]
      simp [c, atPC, addr, show b.pc = addr base 75 from rfl, State.setPC, State.advancePC,
        instructionAddress, BitVec.add_assoc]
    have source : value c 0#5 = value s 0#5 := by
      simp [c, b, a, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    have readAllowed : c.mem.canRead (value c 0#5 + 8) 8 = true := by
      rw [source]
      exact sentRead (Nat.le_of_not_gt skip)
    have sent : (program base).evalInst loadSent c = t := by
      rw [show (program base).evalInst loadSent c = _ from loadAt base c 11 0#5 8 readAllowed, source]
      simp [t, c, b, a, atPC, addr, set, State.setPState, State.advancePC, State.setPC, State.writeReg64,
        instructionAddress, BitVec.add_assoc]
    have last := stepAt base c t t ⟨76, by decide⟩ loadSent image running rfl
      (by decide +kernel) sent (.done t)
    have tail := stepAt base b c t ⟨75, by decide⟩ branch image running rfl
      (by decide +kernel) stay last
    refine ⟨t, ?_, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
    · have suf : Fetched (program base) b
        [.fetch (addr base 75) 4, .fetch (addr base 76) 4, .read (value s 0#5 + 8) 8] t := by
        simpa only [observe, branch, loadSent, show b.pc = addr base 75 from rfl,
          show c.pc = addr base 76 from rfl, show c.readReg64 (.gpr 0) = value s 0#5 from source] using tail
      have skipNat : ¬((value s 25#5).toNat < (s.mem.read64 (value s 0#5)).toNat) := skip
      simpa only [if_neg skipNat] using start suf
    · rw [if_neg skip]
      rfl
    · simpa [t, c, b, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read] using pnA
    · intro _
      simp [t, c, b, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    · intro r h10 h11
      simp [t, c, b, a, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, h10, h11]

private def packetSpace (info : Word) : Word := (info >>> (16 : Nat)) &&& 255

/-- The linked space comparison extracts bits 16 through 23 of the live
record's info word and rejects records in another packet number space. -/
theorem packet_space_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 70) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 70) 4, .fetch (addr base 71) 4, .fetch (addr base 72) 4] t ∧
      t.pc = addr base (if packetSpace (value s 9#5) = value s 20#5 then 73 else 55) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ r : BitVec 5, r ≠ 10#5 → value t r = value s r := by
  let space := packetSpace (value s 9#5)
  let expected := value s 20#5
  let flags := (AddWithCarry64 space (~~~expected) true).2
  let unpack := Instr.bitfield .W64 .UBFM (.gpr 10) (.gpr 9) 16 23
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 20) .LSL 0
  let branch := Instr.bCond .NE (-68)
  let a := atPC base 71 (set s 10 space)
  let b := atPC base 72 (a.setPState flags)
  let t := atPC base (if space = expected then 73 else 55) b
  have shift : evalBitfield .W64 .UBFM (value s 10#5) (value s 9#5) 16 23 = space := by
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [evalBitfield, eq, space, packetSpace,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]
  have step0 : (program base).evalInst unpack s = a := by
    change (set s 10 (evalBitfield .W64 .UBFM (value s 10#5) (value s 9#5) 16 23)).advancePC = a
    rw [shift]
    simp [a, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have p : value a 10#5 = space := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have q : value a 20#5 = expected := by
    simp [a, atPC, set, expected, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  have step1 : (program base).evalInst compare a = b := by
    rw [show (program base).evalInst compare a = _ from compareEffect base a 10#5 20#5, p, q]
    simp [b, a, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have zero : flags.z = decide (space.toNat = expected.toNat) := comparisonZero _ _
  have step2 : (program base).evalInst branch b = t := by
    change (if !flags.z then b.setPC (b.pc + (-68)) else b.advancePC) = t
    by_cases selected : space = expected
    · rw [zero, decide_eq_true (congrArg BitVec.toNat selected)]
      simp [t, atPC, addr, selected, State.setPC, State.advancePC, show b.pc = addr base 72 from rfl,
        instructionAddress, BitVec.add_assoc]
    · rw [zero, decide_eq_false (fun h => selected (BitVec.eq_of_toNat_eq h))]
      simp [t, atPC, addr, selected, State.setPC, show b.pc = addr base 72 from rfl,
        instructionAddress, BitVec.add_assoc]
  have stop := stepAt base b t t ⟨72, by decide⟩ branch image running rfl
    (by decide +kernel) step2 (.done t)
  have next := stepAt base a b t ⟨71, by decide⟩ compare image running rfl
    (by decide +kernel) step1 stop
  have run := stepAt base s a t ⟨70, by decide⟩ unpack image running pc
    (by decide +kernel) step0 next
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_⟩
  · simpa only [observe, branch, compare, unpack, pc, show a.pc = addr base 71 from rfl,
      show b.pc = addr base 72 from rfl] using run
  · intro r other
    simp [t, b, a, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read, other]

/-- The linked scanner checks the live flag and packet space before it
loads a packet number or send timestamp. -/
theorem live_space_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 67)
    (readable : s.mem.canRead (value s 0#5 + 16) 8 = true) :
    let info := s.mem.read64 (value s 0#5 + 16)
    let dead := info &&& 0x1000000 = 0#64
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 67) 4, .read (value s 0#5 + 16) 8,
        .fetch (addr base 68) 4, .fetch (addr base 69) 4] ++
        if dead then [] else [.fetch (addr base 70) 4, .fetch (addr base 71) 4, .fetch (addr base 72) 4]) t ∧
      t.pc = addr base (if dead ∨ packetSpace info ≠ value s 20#5 then 55 else 73) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ value t 9#5 = info ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → value t r = value s r := by
  let info := s.mem.read64 (value s 0#5 + 16)
  let instruction := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16)
  let a := atPC base 68 (set s 9 info)
  have load : (program base).evalInst instruction s = a := by
    rw [show (program base).evalInst instruction s = _ from loadAt base s 9 0#5 16 readable]
    simp [a, atPC, addr, set, info, State.advancePC, State.setPC, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have aInfo : value a 9#5 = info := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have aReg (r : BitVec 5) (other : r ≠ 9#5) : value a r = value s r := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, other]
  obtain ⟨b, test, bPC, bMem, bSP, bStatus, bRegs⟩ :=
    maskGate base a ⟨68, by decide⟩ 9#5 0x1000000 (-56) 55 image running rfl
      (by decide +kernel) (by decide) (by decide +kernel)
      (by change addr base 69 + (-56) = addr base 55; simp [addr, instructionAddress, BitVec.add_assoc])
  rw [aInfo] at bPC
  change b.pc = addr base (if info &&& 0x1000000 = 0#64 then 55 else 70) at bPC
  have bReg (r : BitVec 5) : value b r = value a r := by simp [value, State.readReg64, bRegs]
  have start {t : State} {tail : List MachineEvent} (next : Fetched (program base) b tail t) :
      Fetched (program base) s
        ([.fetch (addr base 67) 4, .read (value s 0#5 + 16) 8,
          .fetch (addr base 68) 4, .fetch (addr base 69) 4] ++ tail) t := by
    have suffix := fetchedAppend base a b t _ _ test next
    have run := stepAt base s a t ⟨67, by decide⟩ instruction image running pc
      (by decide +kernel) load suffix
    simpa only [observe, instruction, pc, value, List.cons_append, List.nil_append] using run
  by_cases dead : info &&& 0x1000000 = 0#64
  · rw [if_pos dead] at bPC
    refine ⟨b, ?_, ?_, bMem, bSP, bStatus, (bReg _).trans aInfo, ?_⟩
    · simpa only [if_pos (show (s.mem.read64 (value s 0#5 + 16)) &&& 0x1000000 = 0#64 from dead)]
        using start (.done b)
    · rw [if_pos (Or.inl dead)]
      exact bPC
    · intro r h _
      exact (bReg r).trans (aReg r h)
  · rw [if_neg dead] at bPC
    have bImage : HasImage base b.mem := by rw [bMem]; exact image
    obtain ⟨t, run, exit, mem, stack, status, regs⟩ := packet_space_guard base b bImage bStatus bPC
    rw [bReg 9#5, aInfo, bReg 20#5, aReg 20#5 (by decide)] at exit
    refine ⟨t, ?_, ?_, mem.trans bMem, stack.trans bSP, status,
      (regs 9#5 (by decide)).trans ((bReg _).trans aInfo), ?_⟩
    · simpa only [if_neg (show ¬((s.mem.read64 (value s 0#5 + 16)) &&& 0x1000000 = 0#64) from dead)]
        using start run
    · by_cases selected : packetSpace info = value s 20#5
      · rw [if_pos selected] at exit
        rw [if_neg (fun h => h.elim dead (fun h => h selected))]
        exact exit
      · rw [if_neg selected] at exit
        rw [if_pos (Or.inr selected)]
        exact exit
    · intro r h9 h10
      exact (regs r h10).trans ((bReg r).trans (aReg r h9))

/-- The linked ring iteration checks the current live-count extent before
setting up the record-pointer lookup. -/
theorem ring_count_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 55)
    (readable : s.mem.canRead (value s 19#5 + 2216) 8 = true) :
    let count := s.mem.read64 (value s 19#5 + 2216)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 55) 4, .read (value s 19#5 + 2216) 8,
        .fetch (addr base 56) 4, .fetch (addr base 57) 4] t ∧
      t.pc = addr base (if count.toNat ≤ (value s 24#5).toNat then 130 else 58) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ r : BitVec 5, r ≠ 9#5 → value t r = value s r := by
  let count := s.mem.read64 (value s 19#5 + 2216)
  let flags := (AddWithCarry64 (value s 24#5) (~~~count) true).2
  let load := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2216)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 9) .LSL 0
  let branch := Instr.bCond .CS 292
  let a := atPC base 56 (set s 9 count)
  let b := atPC base 57 (a.setPState flags)
  let t := atPC base (if count.toNat ≤ (value s 24#5).toNat then 130 else 58) b
  have e0 : (program base).evalInst load s = a := by
    rw [show (program base).evalInst load s = _ from loadAt base s 9 19#5 2216 readable]
    simp [a, count, atPC, addr, State.advancePC, State.setPC, set, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have scanned : value a 24#5 = value s 24#5 := by
    simp [a, set, atPC, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have live : value a 9#5 = count := by
    simp [a, set, atPC, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e1 : (program base).evalInst compare a = b := by
    rw [show (program base).evalInst compare a = _ from compareEffect base a 24#5 9#5, scanned, live]
    simp [b, a, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have cond : flags.c = decide (count.toNat ≤ (value s 24#5).toNat) := comparisonCarry _ _
  have e2 : (program base).evalInst branch b = t := by
    change (if flags.c then b.setPC (b.pc + 292) else b.advancePC) = t
    by_cases h : count.toNat ≤ (value s 24#5).toNat
    · rw [cond, decide_eq_true h]
      simp [b, t, h, atPC, addr, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    · rw [cond, decide_eq_false h]
      simp [b, t, h, atPC, addr, State.setPC, State.setPState, State.advancePC,
        instructionAddress, BitVec.add_assoc]
  have run2 := stepAt base b t t ⟨57, by decide⟩ branch image running rfl
    (by decide +kernel) e2 (.done t)
  have run1 := stepAt base a b t ⟨56, by decide⟩ compare image running rfl
    (by decide +kernel) e1 run2
  have run := stepAt base s a t ⟨55, by decide⟩ load image running pc (by decide +kernel) e0 run1
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_⟩
  · simpa only [observe, load, compare, branch, pc, value,
      show a.pc = addr base 56 from rfl, show b.pc = addr base 57 from rfl] using run
  · intro r other
    simp [t, a, b, atPC, set, value, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, other]

/-- The linked record scan advances one index before examining the record. -/
theorem advance_ring_index (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 66)
    (fits : (value s 24#5).toNat + 1 < 2^64) :
    ∃ t, Fetched (program base) s [.fetch (addr base 66) 4] t ∧
      t.pc = addr base 67 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (value t 24#5).toNat = (value s 24#5).toNat + 1 ∧
      ∀ r : BitVec 5, r ≠ 24#5 → value t r = value s r := by
  let instruction := Instr.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 1 false
  let t := atPC base 67 (set s 24 (value s 24#5 + 1))
  have effect : (program base).evalInst instruction s = t := by
    change (set s 24 (AddWithCarry64 (value s 24#5) 1 false).1).advancePC = t
    rw [noCarryAdd]
    simp [t, atPC, addr, set, State.setPC, State.advancePC, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have step := stepAt base s t t ⟨66, by decide⟩ instruction image running pc
    (by decide +kernel) effect (.done t)
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_⟩
  · simpa only [observe, instruction, pc] using step
  · have result : value t 24#5 = value s 24#5 + 1 := by
      simp [t, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [result, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fits
  · intro r other
    simp [t, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, other]

end Quic.DetectLoss.ARM64
