import Proofs.QuicDetectLossARM64Scan

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The linked ARM64 classifier initialization subtracts the loss delay
only when the current clock has reached it. Earlier clocks use NONE. -/
theorem clock_cutoff (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 37)
    (readable : s.mem.canRead (value s 27#5 + 208) 8 = true) :
    let now := s.mem.read64 (value s 27#5 + 208)
    let delay := value s 22#5
    let valid := delay.toNat ≤ now.toNat
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 37) 4, .read (value s 27#5 + 208) 8,
        .fetch (addr base 38) 4, .fetch (addr base 39) 4] ++
        if valid then [] else [.fetch (addr base 40) 4]) t ∧
      t.pc = addr base 41 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 23#5 = (if valid then now - delay else 0xffffffffffffffff) ∧
      (valid → (value t 23#5).toNat = now.toNat - delay.toNat) ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 23#5 → value t r = value s r := by
  let now := s.mem.read64 (value s 27#5 + 208)
  let delay := value s 22#5
  let flags := (AddWithCarry64 now (~~~delay) true).2
  let load := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 208)
  let subtract := Instr.addSubShift .W64 .SUBS (.gpr 23) (.gpr 9) (.gpr 22) .LSL 0
  let branch := Instr.bCond .CS 8
  let none := Instr.moveWide .W64 .MOVN (.gpr 23) 0 0
  let a := atPC base 38 (set s 9 now)
  let b := atPC base 39 ((set a 23 (now - delay)).setPState flags)
  have e0 : (program base).evalInst load s = a := by
    rw [show (program base).evalInst load s = _ from loadAt base s 9 27#5 208 readable]
    simp [a, now, atPC, addr, State.advancePC, State.setPC, set, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have aNow : value a 9#5 = now := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have aDelay : value a 22#5 = delay := by
    simp [a, delay, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  have e1 : (program base).evalInst subtract a = b := by
    let sum := AddWithCarry64 (value a 9#5) (~~~(value a 22#5)) true
    have effect : (program base).evalInst subtract a =
        ((set a 23 sum.1).setPState sum.2).advancePC := by
      simp [subtract, sum, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, State.writeReg64, set, value]
    rw [effect, show sum = AddWithCarry64 now (~~~delay) true by simp only [sum, aNow, aDelay]]
    have word : (AddWithCarry64 now (~~~delay) true).1 = now - delay := by
      change (1#65 + ((~~~delay).setWidth 65 + now.setWidth 65)).setWidth 64 = _
      bv_omega
    rw [word]
    simp [b, a, flags, set, atPC, addr, State.setPC, State.writeReg64, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have transition {t : State} {tail : List MachineEvent} (next : Fetched (program base) b tail t) :
      Fetched (program base) s
        ([.fetch (addr base 37) 4, .read (value s 27#5 + 208) 8, .fetch (addr base 38) 4] ++ tail) t := by
    have aRun := stepAt base a b t ⟨38, by decide⟩ subtract image running rfl
      (by decide +kernel) e1 next
    have run := stepAt base s a t ⟨37, by decide⟩ load image running pc (by decide +kernel) e0 aRun
    simpa only [observe, load, subtract, pc, value, show a.pc = addr base 38 from rfl] using run
  have carry : flags.c = decide (delay.toNat ≤ now.toNat) := comparisonCarry _ _
  by_cases reached : delay.toNat ≤ now.toNat
  · let t := atPC base 41 b
    have e2 : (program base).evalInst branch b = t := by
      change (if flags.c then b.setPC (b.pc + 8) else b.advancePC) = t
      rw [carry, decide_eq_true reached]
      simp [b, t, atPC, addr, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    have tail := stepAt base b t t ⟨39, by decide⟩ branch image running rfl
      (by decide +kernel) e2 (.done t)
    have run := transition tail
    have valid : (value s 22#5).toNat ≤ (s.mem.read64 (value s 27#5 + 208)).toNat := reached
    have cutoff : value t 23#5 = now - delay := by
      simp [t, b, atPC, value, set, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, ?_⟩
    · simpa only [if_pos valid, observe, branch, show b.pc = addr base 39 from rfl, List.append_nil] using run
    · rw [if_pos reached]
      exact cutoff
    · intro _
      rw [cutoff, BitVec.toNat_sub_of_le reached]
    · intro r h9 h23
      simp [t, b, a, atPC, value, set, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, h9, h23]
  · let c := atPC base 40 b
    let t := atPC base 41 (set c 23 0xffffffffffffffff)
    have e2 : (program base).evalInst branch b = c := by
      change (if flags.c then b.setPC (b.pc + 8) else b.advancePC) = c
      rw [carry, decide_eq_false reached]
      simp [b, c, atPC, addr, State.setPC, State.setPState, State.advancePC,
        instructionAddress, BitVec.add_assoc]
    have e3 : (program base).evalInst none c = t := by
      simp [none, Program.evalInst, execInstWithSvc, c, t, atPC, addr, set, State.setPC,
        State.advancePC, State.writeReg64, State.writeReg, instructionAddress, BitVec.add_assoc]
    have last := stepAt base c t t ⟨40, by decide⟩ none image running rfl
      (by decide +kernel) e3 (.done t)
    have tail := stepAt base b c t ⟨39, by decide⟩ branch image running rfl
      (by decide +kernel) e2 last
    have run := transition tail
    have valid : ¬((value s 22#5).toNat ≤ (s.mem.read64 (value s 27#5 + 208)).toNat) := reached
    refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, fun h => (reached h).elim, ?_⟩
    · simpa only [if_neg valid, observe, branch, none, show b.pc = addr base 39 from rfl,
        show c.pc = addr base 40 from rfl] using run
    · rw [if_neg reached]
      simp [t, atPC, value, set, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    · intro r h9 h23
      simp [t, c, b, a, atPC, value, set, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, h9, h23]

/-- The linked finite-delay path applies the RFC's 1000 microsecond
granularity using an unsigned maximum. -/
theorem granularity_floor (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 34) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 34) 4, .fetch (addr base 35) 4, .fetch (addr base 36) 4] t ∧
      t.pc = addr base 37 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 22#5 = wordMaximum (value s 22#5) 1000 ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 22#5 → value t r = value s r := by
  let delay := value s 22#5
  let flags := (AddWithCarry64 delay (~~~1000#64) true).2
  let granularity := Instr.moveWide .W64 .MOVZ (.gpr 9) 1000 0
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0
  let select := Instr.condSelect .W64 .CSEL (.gpr 22) (.gpr 22) (.gpr 9) .HI
  let a := atPC base 35 (set s 9 1000)
  let b := atPC base 36 (a.setPState flags)
  let t := atPC base 37 (set b 22 (wordMaximum delay 1000))
  have e0 : (program base).evalInst granularity s = a := by
    simp [granularity, Program.evalInst, execInstWithSvc, a, atPC, addr, set, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, pc, instructionAddress, BitVec.add_assoc]
  have aDelay : value a 22#5 = delay := by
    simp [a, delay, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  have aMinimum : value a 9#5 = 1000#64 := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  have e1 : (program base).evalInst compare a = b := by
    rw [show (program base).evalInst compare a = _ from compareEffect base a 22#5 9#5, aDelay, aMinimum]
    simp [a, b, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst select b = t := by
    have condition : ConditionHolds .HI flags = decide ((1000#64).toNat < delay.toNat) := unsignedHi _ _
    have bDelay : value b 22#5 = delay := aDelay
    have minimum : value b 9#5 = 1000#64 := aMinimum
    change (set b 22 (if ConditionHolds .HI flags then value b 22#5 else value b 9#5)).advancePC = t
    rw [condition, bDelay, minimum]
    simp only [decide_eq_true_eq]
    simp [b, t, wordMaximum, atPC, addr, set, State.setPC, State.setPState,
      State.advancePC, State.writeReg64, instructionAddress, BitVec.add_assoc]
  have run2 := stepAt base b t t ⟨36, by decide⟩ select image running rfl
    (by decide +kernel) e2 (.done t)
  have run1 := stepAt base a b t ⟨35, by decide⟩ compare image running rfl
    (by decide +kernel) e1 run2
  have path := stepAt base s a t ⟨34, by decide⟩ granularity image running pc
    (by decide +kernel) e0 run1
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_⟩
  · simpa only [observe, granularity, compare, select, pc, show a.pc = addr base 35 from rfl,
      show b.pc = addr base 36 from rfl] using path
  · simp [t, delay, atPC, set, value, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read]
  · intro r h9 h22
    simp [t, b, a, atPC, set, value, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h9, h22]

/-- If the RTT sum carries, the linked path records NONE for both the delay
word and the cutoff. No finite clock can make an overflowing delay due. -/
theorem overflow_unsets_cutoff (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 32) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 32) 4, .fetch (addr base 33) 4, .fetch (addr base 40) 4] t ∧
      t.pc = addr base 41 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 22#5 = unset ∧ value t 23#5 = unset ∧
      ∀ r : BitVec 5, r ≠ 22#5 → r ≠ 23#5 → value t r = value s r := by
  let saturate := Instr.moveWide .W64 .MOVN (.gpr 22) 0 0
  let jump := Instr.b 28
  let none := Instr.moveWide .W64 .MOVN (.gpr 23) 0 0
  let a := atPC base 33 (set s 22 unset)
  let b := atPC base 40 a
  let t := atPC base 41 (set b 23 unset)
  have e0 : (program base).evalInst saturate s = a := by
    simp [saturate, Program.evalInst, execInstWithSvc, a, atPC, addr, set, unset, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst jump a = b := by
    simp [jump, Program.evalInst, execInstWithSvc, a, b, atPC, addr, State.setPC,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst none b = t := by
    simp [none, Program.evalInst, execInstWithSvc, b, t, atPC, addr, set, unset, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, instructionAddress, BitVec.add_assoc]
  have tail := stepAt base b t t ⟨40, by decide⟩ none image running rfl
    (by decide +kernel) e2 (.done t)
  have middle := stepAt base a b t ⟨33, by decide⟩ jump image running rfl
    (by decide +kernel) e1 tail
  have path := stepAt base s a t ⟨32, by decide⟩ saturate image running pc
    (by decide +kernel) e0 middle
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, ?_⟩
  · simpa only [observe, saturate, jump, none, pc, show a.pc = addr base 33 from rfl,
      show b.pc = addr base 40 from rfl] using path
  · simp [t, b, a, atPC, set, value, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read]
  · simp [t, atPC, set, value, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read]
  · intro r h22 h23
    simp [t, b, a, atPC, set, value, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read, h22, h23]

/-- Before scaling the RTT, the linked body loads both samples and
chooses the unsigned maximum. -/
theorem maximum_rtt (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 26)
    (latestRead : s.mem.canRead (value s 19#5 + 2256) 8 = true)
    (smoothRead : s.mem.canRead (value s 19#5 + 2272) 8 = true) :
    let latest := s.mem.read64 (value s 19#5 + 2256)
    let smooth := s.mem.read64 (value s 19#5 + 2272)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 26) 4, .read (value s 19#5 + 2256) 8,
        .fetch (addr base 27) 4, .read (value s 19#5 + 2272) 8,
        .fetch (addr base 28) 4, .fetch (addr base 29) 4] t ∧
      t.pc = addr base 30 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 9#5 = wordMaximum latest smooth ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → value t r = value s r := by
  let latest := s.mem.read64 (value s 19#5 + 2256)
  let smooth := s.mem.read64 (value s 19#5 + 2272)
  let flags := (AddWithCarry64 latest (~~~smooth) true).2
  let loadLatest := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2256)
  let loadSmooth := Instr.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2272)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0
  let choose := Instr.condSelect .W64 .CSEL (.gpr 9) (.gpr 9) (.gpr 10) .HI
  let a := atPC base 27 (set s 9 latest)
  let b := atPC base 28 (set a 10 smooth)
  let c := atPC base 29 (b.setPState flags)
  let t := atPC base 30 (set c 9 (wordMaximum latest smooth))
  have e0 : (program base).evalInst loadLatest s = a := by
    rw [show (program base).evalInst loadLatest s = _ from loadAt base s 9 19#5 2256 latestRead]
    simp [a, latest, atPC, addr, State.advancePC, State.setPC, set, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have conn : value a 19#5 = value s 19#5 := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e1 : (program base).evalInst loadSmooth a = b := by
    have readable : a.mem.canRead (value a 19#5 + 2272) 8 = true := by rw [conn]; exact smoothRead
    rw [show (program base).evalInst loadSmooth a = _ from loadAt base a 10 19#5 2272 readable, conn]
    simp [a, b, smooth, atPC, addr, State.advancePC, State.setPC, set, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have recent : value b 9#5 = latest := by
    simp [a, b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have averaged : value b 10#5 = smooth := by
    simp [b, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e2 : (program base).evalInst compare b = c := by
    rw [show (program base).evalInst compare b = _ from compareEffect base b 9#5 10#5, recent, averaged]
    simp [b, c, flags, atPC, addr, State.setPC, State.setPState, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst choose c = t := by
    have condition : ConditionHolds .HI flags = decide (smooth.toNat < latest.toNat) := unsignedHi _ _
    have cRecent : value c 9#5 = latest := recent
    have cAveraged : value c 10#5 = smooth := averaged
    change (set c 9 (if ConditionHolds .HI flags then value c 9#5 else value c 10#5)).advancePC = t
    rw [condition, cRecent, cAveraged]
    simp only [decide_eq_true_eq]
    simp [c, t, wordMaximum, atPC, addr, set, State.setPC, State.setPState,
      State.advancePC, State.writeReg64, instructionAddress, BitVec.add_assoc]
  have last := stepAt base c t t ⟨29, by decide⟩ choose image running rfl
    (by decide +kernel) e3 (.done t)
  have third := stepAt base b c t ⟨28, by decide⟩ compare image running rfl
    (by decide +kernel) e2 last
  have second := stepAt base a b t ⟨27, by decide⟩ loadSmooth image running rfl
    (by decide +kernel) e1 third
  have path := stepAt base s a t ⟨26, by decide⟩ loadLatest image running pc (by decide +kernel) e0 second
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_⟩
  · simpa only [observe, loadLatest, loadSmooth, compare, choose, pc, value,
      show a.pc = addr base 27 from rfl, show b.pc = addr base 28 from rfl, show c.pc = addr base 29 from rfl,
      show a.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) from conn] using path
  · simp [t, latest, smooth, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · intro r h9 h10
    simp [t, b, a, c, atPC, set, value, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read, h9, h10]


/-- Exact linked setup from the two RTT samples to the projected loss delay
and cutoff words, with distinct traces for carry and a clock before the delay. -/
theorem delay_and_cutoff (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 26)
    (latestRead : s.mem.canRead (value s 19#5 + 2256) 8 = true)
    (smoothRead : s.mem.canRead (value s 19#5 + 2272) 8 = true)
    (clockRead : s.mem.canRead (value s 27#5 + 208) 8 = true)
    (finiteNow : (s.mem.read64 (value s 27#5 + 208)).toNat < timerNone) :
    let latest := s.mem.read64 (value s 19#5 + 2256)
    let smooth := s.mem.read64 (value s 19#5 + 2272)
    let now := s.mem.read64 (value s 27#5 + 208)
    let rtt := wordMaximum latest smooth
    let shifted := rtt >>> (3 : Nat)
    let overflow := 2^64 ≤ rtt.toNat + shifted.toNat
    let delay := wordDelay latest smooth
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 26) 4, .read (value s 19#5 + 2256) 8,
        .fetch (addr base 27) 4, .read (value s 19#5 + 2272) 8,
        .fetch (addr base 28) 4, .fetch (addr base 29) 4,
        .fetch (addr base 30) 4, .fetch (addr base 31) 4] ++
      if overflow then [.fetch (addr base 32) 4, .fetch (addr base 33) 4, .fetch (addr base 40) 4]
      else [.fetch (addr base 34) 4, .fetch (addr base 35) 4, .fetch (addr base 36) 4,
        .fetch (addr base 37) 4, .read (value s 27#5 + 208) 8,
        .fetch (addr base 38) 4, .fetch (addr base 39) 4] ++
        if delay.toNat ≤ now.toNat then [] else [.fetch (addr base 40) 4]) t ∧
      t.pc = addr base 41 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 22#5 = delay ∧ value t 23#5 = wordCutoff now delay ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → reg ≠ 10#5 → reg ≠ 22#5 → reg ≠ 23#5 → value t reg = value s reg := by
  let latest := s.mem.read64 (value s 19#5 + 2256)
  let smooth := s.mem.read64 (value s 19#5 + 2272)
  let now := s.mem.read64 (value s 27#5 + 208)
  let rtt := wordMaximum latest smooth
  let shifted := rtt >>> (3 : Nat)
  let overflow := 2^64 ≤ rtt.toNat + shifted.toNat
  let delay := wordDelay latest smooth
  obtain ⟨a, loads, aPC, aMem, aSP, aLive, rttA, rA⟩ :=
    maximum_rtt base s image running pc latestRead smoothRead
  have aImage : HasImage base a.mem := by rw [aMem]; exact image
  obtain ⟨b, scale, bPC, bLive, bSP, bMem, delayB, rB⟩ := delay_guard base a aImage aLive aPC
  change value a 9#5 = rtt at rttA
  change value b 22#5 = value a 9#5 + (value a 9#5 >>> (3 : Nat)) at delayB
  change b.pc = addr base
    (if 2^64 ≤ (value a 9#5).toNat + (value a 9#5 >>> (3 : Nat)).toNat then 32 else 34) at bPC
  rw [rttA] at bPC delayB
  change b.pc = addr base (if overflow then 32 else 34) at bPC
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  have starting := fetchedAppend base s a b _ _ loads scale
  by_cases carry : overflow
  · rw [if_pos carry] at bPC
    obtain ⟨t, tail, exit, mem, sp, live, tDelay, tCutoff, regs⟩ :=
      overflow_unsets_cutoff base b bImage bLive bPC
    have delayValue : delay = unset := by
      unfold delay wordDelay
      change (if (rtt + shifted).toNat < rtt.toNat then unset else wordMaximum (rtt + shifted) 1000) = unset
      rw [if_pos ((wrapped rtt shifted).mpr carry)]
    have cutoffValue : wordCutoff now delay = unset := by
      rw [delayValue, wordCutoff, unset_nat, if_neg (Nat.not_le_of_gt finiteNow)]
    refine ⟨t, ?_, exit, mem.trans (bMem.trans aMem), sp.trans (bSP.trans aSP), live, ?_, ?_, ?_⟩
    · have run := fetchedAppend base s b t _ _ starting tail
      change Fetched (program base) s (_ ++ if overflow then _ else _) t
      rw [if_pos carry]
      exact run
    · exact tDelay.trans delayValue.symm
    · exact tCutoff.trans cutoffValue.symm
    · intro reg h9 h10 h22 h23
      exact (regs reg h22 h23).trans ((rB reg h22).trans (rA reg h9 h10))
  · rw [if_neg carry] at bPC
    obtain ⟨c, floorTrace, cPC, cMem, cSP, cLive, cDelay, rC⟩ :=
      granularity_floor base b bImage bLive bPC
    have cImage : HasImage base c.mem := by rw [cMem]; exact bImage
    have clock : value c 27#5 = value s 27#5 :=
      (rC 27#5 (by decide) (by decide)).trans ((rB 27#5 (by decide)).trans (rA 27#5 (by decide) (by decide)))
    have cRead : c.mem.canRead (value c 27#5 + 208) 8 = true := by
      rw [cMem, bMem, aMem, clock]
      exact clockRead
    have delayValue : value c 22#5 = delay := by
      rw [cDelay, delayB]
      unfold delay wordDelay
      change wordMaximum (rtt + shifted) 1000 =
        (if (rtt + shifted).toNat < rtt.toNat then unset else wordMaximum (rtt + shifted) 1000)
      rw [if_neg (mt (wrapped rtt shifted).mp carry)]
    obtain ⟨t, ageTrace, exit, mem, sp, live, cutoff, _, regs⟩ :=
      clock_cutoff base c cImage cLive cPC cRead
    rw [clock, cMem, bMem, aMem, delayValue] at ageTrace cutoff
    refine ⟨t, ?_, exit, mem.trans (cMem.trans (bMem.trans aMem)),
      sp.trans (cSP.trans (bSP.trans aSP)), live, (regs 22#5 (by decide) (by decide)).trans delayValue, ?_, ?_⟩
    · have tail := fetchedAppend base b c t _ _ floorTrace ageTrace
      have run := fetchedAppend base s b t _ _ starting tail
      change Fetched (program base) s (_ ++ if overflow then _ else _) t
      rw [if_neg carry]
      exact run
    · exact cutoff
    · intro reg h9 h10 h22 h23
      exact (regs reg h9 h23).trans ((rC reg h9 h22).trans ((rB reg h22).trans (rA reg h9 h10)))

end Quic.DetectLoss.ARM64
