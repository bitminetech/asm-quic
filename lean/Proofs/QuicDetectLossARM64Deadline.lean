import Models.QuicDetectLossARM64
import Proofs.QuicDetectLossArithmetic

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem atImage {base : Word} {s : State} {i : Instr}
    (n : Fin words.length) (loaded : HasImage base s.mem)
    (pc : s.pc = instructionAddress base n) (d : decode words[n.val] = some i) :
    (program base).fetchMem s.mem s.pc = some i := by
  obtain ⟨aligned, executable, word⟩ := loaded n
  have noExtern : ((program base).externAt? (instructionAddress base n)).isSome = false := rfl
  rw [pc, Program.fetchMem]
  simp only [noExtern, aligned, executable, word, d, Bool.not_true, if_false,
    ne_eq, not_true_eq_false, Bool.false_eq_true]
  exact d

private def sent (s : State) : Word := s.readReg64 (.gpr 11)
private def delay (s : State) : Word := s.readReg64 (.gpr 22)
private def carry (s : State) : Prop := 2^64 ≤ (sent s).toNat + (delay s).toNat

private instance (s : State) : Decidable (carry s) :=
  inferInstanceAs (Decidable (2^64 ≤ (sent s).toNat + (delay s).toNat))

private theorem additionCarry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide (2^64 ≤ a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  rw [Nat.add_comm b.toNat a.toNat]

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

/-- The actual linked ADD and carry branch enter min-deadline handling exactly
when the mathematical deadline fits in an unsigned time word. -/
theorem pending_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 84) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 84) 4, .fetch (instructionAddress base 85) 4] t ∧
      t.pc = instructionAddress base (if carry s then 55 else 86) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      sent t = sent s + delay s ∧
      ∀ r : BitVec 5, r ≠ 11#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let flags := (AddWithCarry64 (sent s) (delay s) false).2
  let u := ((s.writeReg64 (.gpr 11) (sent s + delay s)).setPState flags).setPC
    (instructionAddress base 85)
  let t := u.setPC (instructionAddress base (if carry s then 55 else 86))
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · have fetchA : (program base).fetchMem s.mem s.pc =
        some (.addSubShift .W64 .ADDS (.gpr 11) (.gpr 11) (.gpr 22) .LSL 0) :=
      atImage ⟨84, by decide⟩ image pc (by decide +kernel)
    have evalA :
        (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 11) (.gpr 11) (.gpr 22) .LSL 0) s = u := by
      simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, noCarryAdd, u, sent, delay, flags, State.advancePC,
        State.setPC, State.writeReg64, State.setPState, pc, instructionAddress, BitVec.add_assoc]
    have fetchB : (program base).fetchMem u.mem u.pc = some (.bCond .CS (-120)) :=
      atImage ⟨85, by decide⟩ image rfl (by decide +kernel)
    have evalB : (program base).evalInst (.bCond .CS (-120)) u = t := by
      have bit : u.pstate.c = decide (carry s) := additionCarry _ _
      by_cases h : carry s
      · have yes : flags.c = true := bit.trans (decide_eq_true h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress, BitVec.add_assoc]
      · have no : flags.c = false := bit.trans (decide_eq_false h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, no, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress,
          BitVec.add_assoc]
    have runB : Fetched (program base) u
        (observe u (.bCond .CS (-120)) ++ []) t :=
      Fetched.next (s := u) (t := t) (i := .bCond .CS (-120)) running fetchB (by
        rw [evalB]
        exact .done t)
    have run : Fetched (program base) s
        (observe s (.addSubShift .W64 .ADDS (.gpr 11) (.gpr 11) (.gpr 22) .LSL 0) ++
          (observe u (.bCond .CS (-120)) ++ [])) t :=
      Fetched.next (s := s) (t := t)
        (i := .addSubShift .W64 .ADDS (.gpr 11) (.gpr 11) (.gpr 22) .LSL 0)
        running fetchA (by rw [evalA]; exact runB)
    simpa [observe, pc, u] using run
  · simp [sent, delay, t, u, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  · intro r other
    simp [t, u, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, other]

private def rtt (s : State) : Word := s.readReg64 (.gpr 9)

private def delayCarry (s : State) : Prop :=
  2^64 ≤ (rtt s).toNat + (rtt s >>> 3).toNat

private instance (s : State) : Decidable (delayCarry s) :=
  inferInstanceAs (Decidable (2^64 ≤ (rtt s).toNat + (rtt s >>> 3).toNat))

/-- The linked RTT delay calculation branches to granularity handling when the
shifted sum fits, or to saturation when the addition carries. -/
theorem delay_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 30) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 30) 4, .fetch (instructionAddress base 31) 4] t ∧
      t.pc = instructionAddress base (if delayCarry s then 32 else 34) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      delay t = rtt s + (rtt s >>> 3) ∧
      ∀ reg : BitVec 5, reg ≠ 22#5 → t.readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := by
  let flags := (AddWithCarry64 (rtt s) (rtt s >>> 3) false).2
  let u := ((s.writeReg64 (.gpr 22) (rtt s + (rtt s >>> 3))).setPState flags).setPC
    (instructionAddress base 31)
  let t := u.setPC (instructionAddress base (if delayCarry s then 32 else 34))
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · have fetchA : (program base).fetchMem s.mem s.pc =
        some (.addSubShift .W64 .ADDS (.gpr 22) (.gpr 9) (.gpr 9) .LSR 3) :=
      atImage ⟨30, by decide⟩ image pc (by decide +kernel)
    have evalA :
        (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 22) (.gpr 9) (.gpr 9) .LSR 3) s = u := by
      simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, noCarryAdd, u, rtt, flags, State.advancePC,
        State.setPC, State.writeReg64, State.setPState, pc, instructionAddress, BitVec.add_assoc]
    have fetchB : (program base).fetchMem u.mem u.pc = some (.bCond .CC 12) :=
      atImage ⟨31, by decide⟩ image rfl (by decide +kernel)
    have evalB : (program base).evalInst (.bCond .CC 12) u = t := by
      have bit : u.pstate.c = decide (delayCarry s) := additionCarry _ _
      by_cases h : delayCarry s
      · have yes : flags.c = true := bit.trans (decide_eq_true h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress, BitVec.add_assoc]
      · have no : flags.c = false := bit.trans (decide_eq_false h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, no, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress,
          BitVec.add_assoc]
    have runB : Fetched (program base) u
        (observe u (.bCond .CC 12) ++ []) t :=
      Fetched.next (s := u) (t := t) (i := .bCond .CC 12) running fetchB (by
        rw [evalB]
        exact .done t)
    have run : Fetched (program base) s
        (observe s (.addSubShift .W64 .ADDS (.gpr 22) (.gpr 9) (.gpr 9) .LSR 3) ++
          (observe u (.bCond .CC 12) ++ [])) t :=
      Fetched.next (s := s) (t := t)
        (i := .addSubShift .W64 .ADDS (.gpr 22) (.gpr 9) (.gpr 9) .LSR 3)
        running fetchA (by rw [evalA]; exact runB)
    simpa [observe, pc, u] using run
  · simp [delay, t, u, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  · intro reg other
    simp [t, u, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, other]

private def distance (s : State) : Word := s.readReg64 (.gpr 12)

private def packetThreshold (s : State) : Prop := 3 ≤ (distance s).toNat

private instance (s : State) : Decidable (packetThreshold s) :=
  inferInstanceAs (Decidable (3 ≤ (distance s).toNat))

theorem comparisonCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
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

/-- Packet distance three takes the linked loss path, including equality. -/
theorem packet_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 78) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 78) 4, .fetch (instructionAddress base 79) 4] t ∧
      t.pc = instructionAddress base (if packetThreshold s then 91 else 80) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.regs = s.regs := by
  let flags := (AddWithCarry64 (distance s) (~~~(3#64)) true).2
  let u := (s.setPState flags).setPC
    (instructionAddress base 79)
  let t := u.setPC (instructionAddress base (if packetThreshold s then 91 else 80))
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_⟩
  · have fetchA : (program base).fetchMem s.mem s.pc =
        some (.addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false) :=
      atImage ⟨78, by decide⟩ image pc (by decide +kernel)
    have evalA :
        (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false) s = u := by
      simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, u, distance, flags, State.advancePC,
        State.setPC, State.writeReg64, State.setPState, pc, instructionAddress, BitVec.add_assoc]
    have fetchB : (program base).fetchMem u.mem u.pc = some (.bCond .CS 48) :=
      atImage ⟨79, by decide⟩ image rfl (by decide +kernel)
    have evalB : (program base).evalInst (.bCond .CS 48) u = t := by
      have bit : u.pstate.c = decide (packetThreshold s) := comparisonCarry _ _
      by_cases h : packetThreshold s
      · have yes : flags.c = true := bit.trans (decide_eq_true h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress, BitVec.add_assoc]
      · have no : flags.c = false := bit.trans (decide_eq_false h)
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, no, t, u, h,
          State.advancePC, State.setPC, State.writeReg64, State.setPState, instructionAddress,
          BitVec.add_assoc]
    have runB : Fetched (program base) u
        (observe u (.bCond .CS 48) ++ []) t :=
      Fetched.next (s := u) (t := t) (i := .bCond .CS 48) running fetchB (by
        rw [evalB]
        exact .done t)
    have run : Fetched (program base) s
        (observe s (.addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false) ++
          (observe u (.bCond .CS 48) ++ [])) t :=
      Fetched.next (s := s) (t := t)
        (i := .addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false)
        running fetchA (by rw [evalA]; exact runB)
    simpa [observe, pc, u] using run
  · rfl

/-- Subtraction after the largest-acknowledged guard represents the exact
packet-number distance tested by the following comparison. -/
theorem packet_number_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 77)
    (ordered : (s.readReg64 (.gpr 10)).toNat ≤ (s.readReg64 (.gpr 25)).toNat) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 77) 4, .fetch (instructionAddress base 78) 4,
        .fetch (instructionAddress base 79) 4] t ∧
      t.pc = instructionAddress base
        (if (s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat then 91 else 80) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ∀ reg : BitVec 5, reg ≠ 12 → t.readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := by
  let largest := s.readReg64 (.gpr 25)
  let number := s.readReg64 (.gpr 10)
  let u := (s.writeReg64 (.gpr 12) (largest - number)).setPC (instructionAddress base 78)
  have compare : packetThreshold u ↔ number.toNat + 3 ≤ largest.toNat := by
    change (3 ≤ (distance u).toNat) ↔ _
    have r : distance u = largest - number := by
      simp [u, distance, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have order : number.toNat ≤ largest.toNat := ordered
    rw [r, BitVec.toNat_sub_of_le order]
    omega
  obtain ⟨t, tail, target, halted, stack, sameMem, regs⟩ := packet_guard base u image running rfl
  refine ⟨t, ?_, ?_, halted, stack, sameMem, ?_⟩
  · let instruction := Instr.addSubShift .W64 .SUB (.gpr 12) (.gpr 25) (.gpr 10) .LSL 0
    have fetch : (program base).fetchMem s.mem s.pc = some instruction :=
      atImage ⟨77, by decide⟩ image pc (by decide +kernel)
    have sub : (AddWithCarry64 largest (~~~number) true).1 = largest - number := by
      change (1#65 + ((~~~number).setWidth 65 + largest.setWidth 65)).setWidth 64 = _
      bv_omega
    have effect : (program base).evalInst instruction s = u := by
      simp [instruction, program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal,
        shift64, State.readReg, State.writeReg, State.advancePC, State.setPC, State.writeReg64,
        largest, number, u, pc, instructionAddress, BitVec.add_assoc]
      exact congrArg (s.regs.write (12#5)) sub
    have run := Fetched.next running fetch (effect.symm ▸ tail)
    simpa [observe, instruction, pc] using run
  · simpa only [compare] using target
  · intro reg other
    simp only [State.readReg64]
    rw [regs]
    have notDest : reg ≠ 12#5 := other
    simp [u, State.setPC, State.writeReg64, RegFile.write, RegFile.read, notDest]

theorem comparisonZero (a b : Word) : (AddWithCarry64 a (~~~b) true).2.z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]

private def cutoff (s : State) : Word := s.readReg64 (.gpr 23)

/-- The linked age comparison includes packets whose send time equals cutoff. -/
theorem age_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 82) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 82) 4, .fetch (instructionAddress base 83) 4] t ∧
      t.pc = instructionAddress base (if (sent s).toNat ≤ (cutoff s).toNat then 91 else 84) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      sent t = sent s ∧ t.regs = s.regs := by
  let flags := (AddWithCarry64 (sent s) (~~~(cutoff s)) true).2
  let u := (s.setPState flags).setPC
    (instructionAddress base 83)
  let t := u.setPC (instructionAddress base (if (sent s).toNat ≤ (cutoff s).toNat then 91 else 84))
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, rfl⟩
  · have fetchA : (program base).fetchMem s.mem s.pc =
        some (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) :=
      atImage ⟨82, by decide⟩ image pc (by decide +kernel)
    have evalA :
        (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) s = u := by
      simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, u, sent, cutoff, flags, State.advancePC,
        State.setPC, State.writeReg64, State.setPState, pc, instructionAddress, BitVec.add_assoc]
    have fetchB : (program base).fetchMem u.mem u.pc = some (.bCond .LS 32) :=
      atImage ⟨83, by decide⟩ image rfl (by decide +kernel)
    have evalB : (program base).evalInst (.bCond .LS 32) u = t := by
      have carryBit : flags.c = decide ((cutoff s).toNat ≤ (sent s).toNat) :=
        comparisonCarry _ _
      have zeroBit : flags.z = decide ((sent s).toNat = (cutoff s).toNat) :=
        comparisonZero _ _
      by_cases h : (sent s).toNat < (cutoff s).toNat
      · have no : flags.c = false := carryBit.trans (decide_eq_false (by omega))
        simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, no, t, u,
          Nat.le_of_lt h, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
      · have yes : flags.c = true := carryBit.trans (decide_eq_true (by omega))
        by_cases same : (sent s).toNat = (cutoff s).toNat
        · have equal : flags.z = true := zeroBit.trans (decide_eq_true same)
          simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, equal, t, u,
            same, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
        · have unequal : flags.z = false := zeroBit.trans (decide_eq_false same)
          have tooNew : ¬(sent s).toNat ≤ (cutoff s).toNat := by omega
          simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, unequal, t, u,
            tooNew, State.advancePC, State.setPC, State.setPState, instructionAddress,
            BitVec.add_assoc]
    have runB : Fetched (program base) u
        (observe u (.bCond .LS 32) ++ []) t :=
      Fetched.next (s := u) (t := t) (i := .bCond .LS 32) running fetchB (by
        rw [evalB]
        exact .done t)
    have run : Fetched (program base) s
        (observe s (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) ++
          (observe u (.bCond .LS 32) ++ [])) t :=
      Fetched.next (s := s) (t := t)
        (i := .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0)
        running fetchA (by rw [evalA]; exact runB)
    simpa [observe, pc, u] using run

/-- The sentinel bypasses the age comparison and continues to deadline
handling. A finite cutoff enters that comparison. -/
theorem cutoff_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 80) :
    ∃ t, Fetched (program base) s
      ([.fetch (instructionAddress base 80) 4, .fetch (instructionAddress base 81) 4] ++
        if cutoff s = -1 then [] else
          [.fetch (instructionAddress base 82) 4, .fetch (instructionAddress base 83) 4]) t ∧
      t.pc = instructionAddress base
        (if cutoff s ≠ -1 ∧ (sent s).toNat ≤ (cutoff s).toNat then 91 else 84) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  let flags := (AddWithCarry64 (cutoff s) 1 false).2
  let u := (s.setPState flags).setPC (instructionAddress base 81)
  let cmn := Instr.addSubImm .W64 .ADDS .xzr (.gpr 23) 1 false
  have fetchA : (program base).fetchMem s.mem s.pc = some cmn :=
    atImage ⟨80, by decide⟩ image pc (by decide +kernel)
  have evalA : (program base).evalInst cmn s = u := by
    simp [cmn, program, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, State.writeReg64, cutoff, u, flags, State.advancePC, State.setPC, State.setPState, pc,
      instructionAddress, BitVec.add_assoc]
  have zero : flags.z = decide (cutoff s = -1) := by
    change ((AddWithCarry64 (cutoff s) 1 false).1 == 0#64) = _
    rw [noCarryAdd]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  let branch := Instr.bCond .EQ 12
  have fetchB : (program base).fetchMem u.mem u.pc = some branch :=
    atImage ⟨81, by decide⟩ image rfl (by decide +kernel)
  have mkRun {trace t} (rest : Fetched (program base) ((program base).evalInst branch u) trace t) :
      Fetched (program base) s
        ([.fetch (instructionAddress base 80) 4, .fetch (instructionAddress base 81) 4] ++ trace) t := by
    have b := Fetched.next (s := u) running fetchB rest
    have run : Fetched (program base) s (observe s cmn ++ (observe u branch ++ trace)) t :=
      Fetched.next running fetchA (by rw [evalA]; exact b)
    simpa [observe, cmn, branch, pc, u] using run
  by_cases absent : cutoff s = -1
  · let t := u.setPC (instructionAddress base 84)
    have yes := zero.trans (decide_eq_true absent)
    have effect : (program base).evalInst branch u = t := by
      simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, yes, branch, t, u,
        State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    refine ⟨t, ?_, ?_, running, rfl, rfl, rfl⟩
    · simpa [absent] using mkRun (effect.symm ▸ Fetched.done (p := program base) t)
    · simp [absent, t, State.setPC]
  · let v := u.setPC (instructionAddress base 82)
    have no := zero.trans (decide_eq_false absent)
    have effect : (program base).evalInst branch u = v := by
      simp [program, Program.evalInst, execInstWithSvc, ConditionHolds, no, branch, v, u,
        State.advancePC, State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    obtain ⟨t, tail, pc, status, sp, memory, _, regs⟩ := age_guard base v image running rfl
    refine ⟨t, ?_, ?_, status, sp, memory, regs⟩
    · have run := mkRun (trace := [.fetch (instructionAddress base 82) 4,
        .fetch (instructionAddress base 83) 4]) (effect.symm ▸ tail)
      simpa only [if_neg absent] using run
    · simpa only [absent, ne_eq, not_false_eq_true, true_and] using pc

/-- The linked classifier implements the disjunction of the two inclusive
thresholds after the packet's number space and largest-ACK gates. -/
theorem classifier (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 77)
    (ordered : (s.readReg64 (.gpr 10)).toNat ≤ (s.readReg64 (.gpr 25)).toNat) :
    ∃ t, Fetched (program base) s
      ([.fetch (instructionAddress base 77) 4, .fetch (instructionAddress base 78) 4,
        .fetch (instructionAddress base 79) 4] ++
      if (s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat then [] else
        ([.fetch (instructionAddress base 80) 4, .fetch (instructionAddress base 81) 4] ++
        if cutoff s = -1 then [] else
          [.fetch (instructionAddress base 82) 4, .fetch (instructionAddress base 83) 4])) t ∧
      t.pc = instructionAddress base
        (if (s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat ∨
          cutoff s ≠ -1 ∧ (sent s).toNat ≤ (cutoff s).toNat then 91 else 84) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ∀ r : BitVec 5, r ≠ 12#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨u, entry, next, active, stackFrame, intact, regs⟩ :=
    packet_number_gate base s image running pc ordered
  by_cases numberThreshold :
      (s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat
  · refine ⟨u, ?_, ?_, active, stackFrame, intact, regs⟩
    · simpa only [if_pos numberThreshold, List.append_nil] using entry
    · simpa only [numberThreshold, true_or, if_true] using next
  · have uPC : u.pc = instructionAddress base 80 := by
      simpa only [if_neg numberThreshold] using next
    obtain ⟨t, age, target, status, stack, memory, ageRegs⟩ :=
      cutoff_gate base u (intact.symm ▸ image) active uPC
    have timeSame : sent u = sent s := regs 11 (by decide)
    have cutoffSame : cutoff u = cutoff s := regs 23 (by decide)
    have compose (a b : State) (x y : List MachineEvent)
        (head : Fetched (program base) a x b) (tail : Fetched (program base) b y t) :
        Fetched (program base) a (x ++ y) t := by
      induction head with
      | done => exact tail
      | next active fetch _ ih =>
        rw [List.append_assoc]
        exact .next active fetch (ih tail)
    refine ⟨t, ?_, ?_, status, stack.trans stackFrame, memory.trans intact, ?_⟩
    · simpa only [if_neg numberThreshold, ← cutoffSame] using compose s u _ _ entry age
    · simpa only [numberThreshold, false_or, timeSame, cutoffSame] using target
    · intro r other
      rw [show t.readReg64 (.gpr r) = u.readReg64 (.gpr r) by simp [State.readReg64, ageRegs]]
      exact regs r other

theorem stepAt (base : Word) (s u t : State)
    (index : Fin words.length) (ins : Instr)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base index)
    (decodeWord : decode words[index.val] = some ins)
    (effect : (program base).evalInst ins s = u)
    (suffix : Fetched (program base) u events t) :
    Fetched (program base) s (observe s ins ++ events) t :=
  .next running (atImage index image pc decodeWord) (effect.symm ▸ suffix)

private def timerAddress (s : State) : Word := s.readReg64 (.gpr 21) + 56

private theorem timerAddress_eq (s : State) :
    s.readReg64 (.gpr 21#5) + 56#64 = timerAddress s := rfl

private def pendingMinimum (s : State) : Word :=
  let prior := s.mem.read64 (timerAddress s)
  if (sent s).toNat < prior.toNat then sent s else prior

/-- Once deadline addition fits, the exact ARM64 code stores the unsigned
minimum and returns to the ring scan, with one read and one eight-byte write. -/
theorem commit_pending_deadline (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 86)
    (readable : s.mem.canRead (timerAddress s) 8 = true)
    (writable : s.mem.canWrite (timerAddress s) 8 = true)
    (disjointImage : HasImage base (s.mem.write64 (timerAddress s) (pendingMinimum s))) :
    ∃ t, Fetched (program base) s
      [.fetch (instructionAddress base 86) 4, .read (timerAddress s) 8,
        .fetch (instructionAddress base 87) 4, .fetch (instructionAddress base 88) 4,
        .fetch (instructionAddress base 89) 4, .write (timerAddress s) 8,
        .fetch (instructionAddress base 90) 4] t ∧
      t.pc = instructionAddress base 55 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (timerAddress s) (pendingMinimum s) ∧
      (pendingMinimum s).toNat = min (sent s).toNat (s.mem.read64 (timerAddress s)).toNat ∧
      ∀ r : BitVec 5, r ≠ 12#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let prior := s.mem.read64 (timerAddress s)
  let flags := (AddWithCarry64 (sent s) (~~~prior) true).2
  let a := (s.writeReg64 (.gpr 12) prior).setPC (instructionAddress base 87)
  let b := (a.setPState flags).setPC (instructionAddress base 88)
  let c := (b.writeReg64 (.gpr 12) (pendingMinimum s)).setPC (instructionAddress base 89)
  let d := (c.setMem (s.mem.write64 (timerAddress s) (pendingMinimum s))).setPC
    (instructionAddress base 90)
  let t := d.setPC (instructionAddress base 55)
  let load := Instr.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 21) 56)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0
  let select := Instr.condSelect .W64 .CSEL (.gpr 12) (.gpr 11) (.gpr 12) .CC
  let save := Instr.str .X64 (.gpr 12) (.Offset (.gpr 21) 56)
  let jump := Instr.b (-140)
  have e0 : (program base).evalInst load s = a := by
    simp [load, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      a, prior, timerAddress] at readable ⊢
    simp [readable, State.advancePC, State.setPC, State.writeReg64, pc, instructionAddress,
      BitVec.add_assoc]
  have e1 : (program base).evalInst compare a = b := by
    simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, a, b, sent, flags, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, State.setPState, RegFile.write, RegFile.read,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst select b = c := by
    have bit : b.pstate.c = decide (prior.toNat ≤ (sent s).toNat) := comparisonCarry _ _
    by_cases smaller : (sent s).toNat < prior.toNat
    · have borrow : flags.c = false := bit.trans (decide_eq_false (Nat.not_le_of_gt smaller))
      have small : (s.regs.regs 11#5).toNat < (s.mem.read64 (timerAddress s)).toNat := smaller
      simp [select, Program.evalInst, execInstWithSvc, ConditionHolds, borrow, c, pendingMinimum,
        small, prior, b, a, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
        State.advancePC, State.setPC, State.setPState, RegFile.write, RegFile.read, sent,
        instructionAddress, BitVec.add_assoc]
    · have enough : flags.c = true := bit.trans (decide_eq_true (Nat.le_of_not_gt smaller))
      have big : ¬(s.regs.regs 11#5).toNat < (s.mem.read64 (timerAddress s)).toNat := smaller
      simp [select, Program.evalInst, execInstWithSvc, ConditionHolds, enough, c, pendingMinimum,
        big, prior, b, a, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
        State.advancePC, State.setPC, State.setPState, RegFile.write, RegFile.read, sent,
        instructionAddress, BitVec.add_assoc]
  have addrC : timerAddress c = timerAddress s := by
    simp [timerAddress, c, b, a, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read]
  have valueC : c.readReg64 (.gpr 12) = pendingMinimum s := by
    simp [c, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e3 : (program base).evalInst save c = d := by
    have allowed : c.mem.canWrite (c.readReg64 (.gpr 21#5) + 56#64) 8 = true := by
      rw [timerAddress_eq, addrC]
      exact writable
    have store : (program base).evalInst save c =
        (c.setMem (c.mem.write64 (c.readReg64 (.gpr 21#5) + 56#64) (c.readReg64 (.gpr 12)))).advancePC := by
      simp [save, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]
    rw [store, timerAddress_eq, addrC, valueC]
    simp [c, d, b, a, State.advancePC, State.setPC, State.setMem, State.setPState,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst jump d = t := by
    simp [jump, Program.evalInst, execInstWithSvc, d, t, State.setPC, instructionAddress,
      BitVec.add_assoc]
  have v4 := stepAt base d t t ⟨90, by decide⟩ jump disjointImage running rfl
    (by decide +kernel) e4 (.done t)
  have v3 := stepAt base c d t ⟨89, by decide⟩ save image running rfl
    (by decide +kernel) e3 v4
  have v2 := stepAt base b c t ⟨88, by decide⟩ select image running rfl
    (by decide +kernel) e2 v3
  have v1 := stepAt base a b t ⟨87, by decide⟩ compare image running rfl
    (by decide +kernel) e1 v2
  have v0 := stepAt base s a t ⟨86, by decide⟩ load image running pc
    (by decide +kernel) e0 v1
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · simpa [observe, pc, a, b, c, d, load, compare, select, save, jump, timerAddress_eq, addrC]
      using v0
  · change (if (sent s).toNat < prior.toNat then sent s else prior).toNat =
      min (sent s).toNat prior.toNat
    split <;> omega
  · intro r other
    simp [t, d, c, b, a, State.setPC, State.setMem, State.setPState, State.readReg64, State.writeReg64,
      RegFile.write, RegFile.read, other]

/-- The fetched threshold path matches the RFC when the cutoff is supplied by
the checked word calculation. -/
theorem classifier_rfc (base : Word) (s : State) (now latest smooth : Word)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 77)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : cutoff s = wordCutoff now (wordDelay latest smooth))
    (ordered : (s.readReg64 (.gpr 10)).toNat ≤ (s.readReg64 (.gpr 25)).toNat) :
    ∃ t, Fetched (program base) s
      ([.fetch (instructionAddress base 77) 4, .fetch (instructionAddress base 78) 4,
        .fetch (instructionAddress base 79) 4] ++
      if (s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat then [] else
        ([.fetch (instructionAddress base 80) 4, .fetch (instructionAddress base 81) 4] ++
        if cutoff s = -1 then [] else
          [.fetch (instructionAddress base 82) 4, .fetch (instructionAddress base 83) 4])) t ∧
      t.pc = instructionAddress base
        (if ThresholdLoss now.toNat latest.toNat smooth.toNat (s.readReg64 (.gpr 25)).toNat
          ⟨0, (s.readReg64 (.gpr 10)).toNat, (sent s).toNat, false, false⟩ then 91 else 84) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ∀ r : BitVec 5, r ≠ 12#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have threshold := word_classifier_threshold now latest smooth
    (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 10)) (sent s) finiteNow
  dsimp only at threshold
  rw [← cutoffReady] at threshold
  have equivalence :
      ((s.readReg64 (.gpr 10)).toNat + 3 ≤ (s.readReg64 (.gpr 25)).toNat ∨
        cutoff s ≠ -1 ∧ (sent s).toNat ≤ (cutoff s).toNat) ↔ _ := threshold
  obtain ⟨t, trace, target, active, sp, memory, regs⟩ := classifier base s image running pc ordered
  exact ⟨t, trace, by simpa only [equivalence] using target, active, sp, memory, regs⟩

end Quic.DetectLoss.ARM64
