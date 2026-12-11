import Proofs.QuicHistoryReserveARM64Fetch

namespace Quic.HistoryReserve.ARM64

open Arm64
private abbrev Word := BitVec 64

private def flags (a b : Word) : PState :=
  (AddWithCarry64 a (~~~b) true).2

private theorem subCarry (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem carryFlag (a b : Word) : (flags a b).c = decide (b.toNat ≤ a.toNat) := by
  have aBound := a.isLt
  have bBound := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem zeroFlag (a b : Word) : (flags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rwa [BitVec.sub_add_cancel] at h'
  · intro h
    rw [h, BitVec.sub_self]

private theorem unsignedHigher (a b : Word) :
    ConditionHolds .HI (flags a b) = decide (b < a) := by
  simp only [ConditionHolds, carryFlag, zeroFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  change (b.toNat ≤ a.toNat ∧ a ≠ b) ↔ b.toNat < a.toNat
  have equality : a = b ↔ a.toNat = b.toNat := BitVec.toNat_eq
  simp only [ne_eq, equality]
  omega

private theorem compare (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (flags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, flags, State.writeReg64]

private theorem fetched {base : Word} {state : State} (image : HasImage base state.mem)
    (running : state.status = .Running) (i : Fin words.length)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * i.val)) (instruction : Instr)
    (checked : decode words[i.val] = some instruction) :
    Step (program base) state ((program base).evalInst instruction state) := by
  apply Step.exec running
  rw [pc, fetch_instruction image i, checked]

/-- The cutoff gate leaves memory untouched and jumps to the growth decision
exactly when the current history entry lies strictly after the oldest endpoint. -/
theorem cutoff_decision (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 196) :
    let cmp := (s.setPState (flags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 14)))).advancePC
    let after :=
      if s.readReg64 (.gpr 14) < s.readReg64 (.gpr 9) then cmp.setPC (base + 216)
      else cmp.setPC (base + 204)
    Step (program base) s cmp ∧ Step (program base) cmp after ∧ after.mem = s.mem := by
  dsimp only
  let cmp := (s.setPState (flags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 14)))).advancePC
  have compareStep := fetched image running ⟨49, by decide +kernel⟩ pc
    (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 14) .LSL 0) (by decide +kernel)
  rw [compare] at compareStep
  refine ⟨compareStep, ?_, ?_⟩
  · have afterCmp : cmp.pc = base + 200 := by
      change s.pc + 4 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have branchStep := fetched (state := cmp) image running ⟨50, by decide +kernel⟩ afterCmp
      (.bCond .HI 16) (by decide +kernel)
    have effect :
        (program base).evalInst (.bCond .HI 16) cmp =
          if s.readReg64 (.gpr 14) < s.readReg64 (.gpr 9) then cmp.setPC (base + 216)
          else cmp.setPC (base + 204) := by
      change (if ConditionHolds .HI (flags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 14))) then
        cmp.setPC (cmp.pc + 16) else cmp.advancePC) = _
      rw [unsignedHigher]
      by_cases high : s.readReg64 (.gpr 14) < s.readReg64 (.gpr 9)
      · simp only [high, decide_true, if_true, afterCmp, BitVec.add_assoc]
        rfl
      · simp only [high, decide_false, Bool.false_eq_true, if_false]
        change cmp.setPC (cmp.pc + 4) = _
        rw [afterCmp, BitVec.add_assoc]
        rfl
    rwa [effect] at branchStep
  · split <;> rfl

/-- The first instruction of the history scan tests its remaining count
before any source load. -/
theorem cutoff_empty (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 188) (empty : s.readReg64 (.gpr 24) = 0) :
    Step (program base) s (s.setPC (base + 216)) := by
  have edge := fetched image running ⟨47, by decide +kernel⟩ pc
    (.cbz .W64 false (.gpr 24) 28) (by decide +kernel)
  have effect : (program base).evalInst (.cbz .W64 false (.gpr 24) 28) s =
      s.setPC (base + 216) := by
    change (if s.readReg64 (.gpr 24) == 0 then s.setPC (s.pc + 28) else s.advancePC) = _
    simp only [empty, beq_self_eq_true, if_true, pc, BitVec.add_assoc]
    rfl
  rwa [effect] at edge

/-- A nonempty scan loads only the time word of the oldest entry still under
consideration. The number, space and ACK bit are not read by this gate. -/
theorem cutoff_read (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 188) (notEmpty : s.readReg64 (.gpr 24) ≠ 0)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 8) 8 = true) :
    Step (program base) s s.advancePC ∧
    Step (program base) s.advancePC
      ((s.advancePC.writeReg64 (.gpr 9)
        (s.mem.read64 (s.readReg64 (.gpr 25) + 8))).advancePC) := by
  have edge := fetched image running ⟨47, by decide +kernel⟩ pc
    (.cbz .W64 false (.gpr 24) 28) (by decide +kernel)
  have effect : (program base).evalInst (.cbz .W64 false (.gpr 24) 28) s =
      s.advancePC := by
    change (if s.readReg64 (.gpr 24) == 0 then s.setPC (s.pc + 28) else s.advancePC) = _
    simp only [beq_iff_eq, notEmpty, if_false]
  rw [effect] at edge
  refine ⟨edge, ?_⟩
  have pc2 : s.advancePC.pc = base + 192 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let load : Instr := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 25) 8)
  have readEdge := fetched (state := s.advancePC) image running ⟨48, by decide +kernel⟩ pc2
    load (by decide +kernel)
  have readEffect : (program base).evalInst load s.advancePC =
      ((s.advancePC.writeReg64 (.gpr 9)
        (s.mem.read64 (s.readReg64 (.gpr 25) + 8))).advancePC) := by
    change s.mem.canRead (s.regs.read 25#5 + 8#64) 8 = true at readable
    simp [load, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.readReg64,
      State.writeReg, State.advancePC, readable]
  rwa [readEffect] at readEdge

theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem subtractOne (a : Word) : (AddWithCarry64 a (~~~(1#64)) true).1 = a - 1 :=
  subCarry a 1

/-- An entry at or before the cutoff advances the source by one entry,
reduces the count, and returns to the zero-count test without a state store. -/
theorem cutoff_skip (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 204) :
    let advanced := (s.writeReg64 (.gpr 25) (s.readReg64 (.gpr 25) + 24)).advancePC
    let decremented := (advanced.writeReg64 (.gpr 24) (s.readReg64 (.gpr 24) - 1)).advancePC
    Step (program base) s advanced ∧
      Step (program base) advanced decremented ∧
      Step (program base) decremented (decremented.setPC (base + 188)) := by
  dsimp only
  let advanced := (s.writeReg64 (.gpr 25) (s.readReg64 (.gpr 25) + 24)).advancePC
  let decremented := (advanced.writeReg64 (.gpr 24) (s.readReg64 (.gpr 24) - 1)).advancePC
  let add : Instr := .addSubImm .W64 .ADD (.gpr 25) (.gpr 25) 24 false
  let sub : Instr := .addSubImm .W64 .SUB (.gpr 24) (.gpr 24) 1 false
  have addEffect : (program base).evalInst add s = advanced := by
    simp [add, advanced, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, addCarry]
  have subEffect : (program base).evalInst sub advanced = decremented := by
    have kept : advanced.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
      simp [advanced, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
    change (advanced.writeReg64 (.gpr 24)
      (AddWithCarry64 (advanced.readReg64 (.gpr 24)) (~~~(1#64)) true).1).advancePC = _
    rw [subtractOne, kept]
  have addStep := fetched image running ⟨51, by decide +kernel⟩ pc add (by decide +kernel)
  rw [addEffect] at addStep
  refine ⟨addStep, ?_, ?_⟩
  · have afterAdd : advanced.pc = base + 208 := by
      change s.pc + 4 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have subStep := fetched (state := advanced) image running ⟨52, by decide +kernel⟩ afterAdd sub
      (by decide +kernel)
    rwa [subEffect] at subStep
  · have afterSub : decremented.pc = base + 212 := by
      change s.pc + 4 + 4 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have jumpStep := fetched (state := decremented) image running ⟨53, by decide +kernel⟩ afterSub
      (.b (-24)) (by decide +kernel)
    change Step (program base) decremented (decremented.setPC (decremented.pc + (-24))) at jumpStep
    rw [afterSub, BitVec.add_assoc] at jumpStep
    exact jumpStep

inductive ScanSteps (p : Program) : State → State → Prop where
  | done (s : State) : ScanSteps p s s
  | next {s t u : State} : Step p s t → ScanSteps p t u → ScanSteps p s u

def timeWords (memory : Memory) (source : Word) : List Word → Prop
  | [] => True
  | time :: remaining => memory.canRead (source + 8) 8 = true ∧
    memory.read64 (source + 8) = time ∧ timeWords memory (source + 24) remaining

/-- The actual fetched scan skips exactly the initial entries at or before the
cutoff. The source and count at completion describe the same suffix. -/
theorem fetched_history_scan (base : Word) (s : State) (rows : List Word) (cutoff : Word)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 188)
    (cutoffAt : s.readReg64 (.gpr 14) = cutoff)
    (countAt : s.readReg64 (.gpr 24) = BitVec.ofNat 64 rows.length)
    (bounded : rows.length < 2 ^ 64)
    (input : timeWords s.mem (s.readReg64 (.gpr 25)) rows) :
    let suffix := rows.dropWhile (fun t => decide (t ≤ cutoff))
    ∃ out, ScanSteps (program base) s out ∧ out.pc = base + 216 ∧ out.mem = s.mem ∧
      out.readReg64 (.gpr 24) = BitVec.ofNat 64 suffix.length ∧
      out.readReg64 (.gpr 25) =
        s.readReg64 (.gpr 25) + BitVec.ofNat 64 (24 * (rows.length - suffix.length)) := by
  induction rows generalizing s with
  | nil =>
    have empty : s.readReg64 (.gpr 24) = 0 := countAt
    refine ⟨s.setPC (base + 216), .next (cutoff_empty base s image running pc empty) (.done _),
      rfl, rfl, countAt, ?_⟩
    exact (BitVec.add_zero _).symm
  | cons time tail ih =>
    obtain ⟨readable, timeAt, tailInput⟩ := input
    have nonempty : s.readReg64 (.gpr 24) ≠ 0 := by
      intro bad
      have natBad := congrArg BitVec.toNat (countAt.symm.trans bad)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] at natBad
      simp at natBad
    let loaded := ((s.advancePC.writeReg64 (.gpr 9)
        (s.mem.read64 (s.readReg64 (.gpr 25) + 8))).advancePC)
    have loadSteps := cutoff_read base s image running pc nonempty readable
    have loadPC : loaded.pc = base + 196 := by
      change s.pc + 4 + 4 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have loadedTime : loaded.readReg64 (.gpr 9) = time := by
      simpa [loaded, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
        using timeAt
    have loadedCutoff : loaded.readReg64 (.gpr 14) = cutoff := by
      simpa [loaded, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
        using cutoffAt
    have branch := cutoff_decision base loaded image running loadPC
    dsimp only at branch
    rw [loadedTime, loadedCutoff] at branch
    let cmp := (loaded.setPState (flags time cutoff)).advancePC
    by_cases later : cutoff < time
    · have stop : ¬ time ≤ cutoff := BitVec.not_le.mpr later
      rw [if_pos later] at branch
      refine ⟨cmp.setPC (base + 216),
        .next loadSteps.1 (.next loadSteps.2 (.next branch.1 (.next branch.2.1 (.done _)))),
        rfl, rfl, ?_, ?_⟩
      · simpa [stop, cmp, loaded, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
          State.setPState, RegFile.read, RegFile.write] using countAt
      · simp [stop, cmp, loaded, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
          State.setPState, RegFile.read, RegFile.write]
    · have drop : time ≤ cutoff := BitVec.not_lt.mp later
      rw [if_neg later] at branch
      let atSkip := cmp.setPC (base + 204)
      let advanced := (atSkip.writeReg64 (.gpr 25) (atSkip.readReg64 (.gpr 25) + 24)).advancePC
      let decremented := (advanced.writeReg64 (.gpr 24) (atSkip.readReg64 (.gpr 24) - 1)).advancePC
      let next := decremented.setPC (base + 188)
      have skip := cutoff_skip base atSkip image running rfl
      have nextCutoff : next.readReg64 (.gpr 14) = cutoff := by
        simpa [next, decremented, advanced, atSkip, cmp, loaded, State.readReg64, State.writeReg64,
          State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write] using cutoffAt
      have nextCount : next.readReg64 (.gpr 24) = BitVec.ofNat 64 tail.length := by
        change atSkip.readReg64 (.gpr 24) - 1 = _
        have same : atSkip.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
          simp [atSkip, cmp, loaded, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
            State.setPState, RegFile.read, RegFile.write]
        rw [same, countAt, List.length_cons, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ 1#64
      have nextSource : next.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) + 24 := by
        simp [next, decremented, advanced, atSkip, cmp, loaded, State.readReg64, State.writeReg64,
          State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write]
      have nextInput : timeWords next.mem (next.readReg64 (.gpr 25)) tail := by
        rw [nextSource]
        exact tailInput
      obtain ⟨out, steps, outPC, outMemory, outCount, outSource⟩ :=
        ih next image running rfl nextCutoff nextCount (by simp at bounded; omega) nextInput
      refine ⟨out, .next loadSteps.1 (.next loadSteps.2 (.next branch.1 (.next branch.2.1
        (.next skip.1 (.next skip.2.1 (.next skip.2.2 steps)))))), outPC, outMemory, ?_, ?_⟩
      · simpa [drop] using outCount
      · rw [nextSource] at outSource
        simp only [List.dropWhile_cons, drop, decide_true, if_true, List.length_cons]
        have lengthBound : (tail.dropWhile (fun t => decide (t ≤ cutoff))).length ≤ tail.length :=
          (List.dropWhile_sublist _).length_le
        have delta : 24 * (tail.length + 1 - (tail.dropWhile (fun t => decide (t ≤ cutoff))).length) =
            24 + 24 * (tail.length - (tail.dropWhile (fun t => decide (t ≤ cutoff))).length) := by omega
        rw [delta, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact outSource

/-- After an ineligible ring record, the linked loop advances to the next
record and wraps from the trailer address to the ring's first slot. -/
theorem ring_skip (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 160) :
    ∃ out, ScanSteps (program base) s out ∧ out.mem = s.mem ∧ out.pc = base + 124 ∧
      out.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) - 1 ∧
      out.readReg64 (.gpr 12) =
        if s.readReg64 (.gpr 12) + 128 = s.readReg64 (.gpr 21)
        then s.readReg64 (.gpr 9) else s.readReg64 (.gpr 12) + 128 := by
  let candidate := s.readReg64 (.gpr 12) + 128
  let boundary := s.readReg64 (.gpr 21)
  let address := if candidate = boundary then s.readReg64 (.gpr 9) else candidate
  let add : Instr := .addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 128 false
  let check : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0
  let wrap : Instr := .condSelect .W64 .CSEL (.gpr 12) (.gpr 9) (.gpr 12) .EQ
  let dec : Instr := .addSubImm .W64 .SUB (.gpr 13) (.gpr 13) 1 false
  let a := (s.writeReg64 (.gpr 12) candidate).advancePC
  let b := (a.setPState (flags candidate boundary)).advancePC
  let c := (b.writeReg64 (.gpr 12) address).advancePC
  let d := (c.writeReg64 (.gpr 13) (s.readReg64 (.gpr 13) - 1)).advancePC
  have effectAdd : (program base).evalInst add s = a := by
    simp [add, a, candidate, Program.evalInst, execInstWithSvc, evalAddSub,
      State.readReg, State.writeReg, addCarry]
  have effectCmp : (program base).evalInst check a = b := by
    rw [compare]
    simp [a, b, boundary, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]
  have effectWrap : (program base).evalInst wrap b = c := by
    have pstate : b.pstate = flags candidate boundary := rfl
    have head : b.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := by
      simp [a, b, State.readReg64, State.writeReg64, State.advancePC, State.setPState,
        RegFile.read, RegFile.write]
    have next : b.readReg64 (.gpr 12) = candidate := by
      simp [a, b, State.readReg64, State.writeReg64, State.advancePC, State.setPState,
        RegFile.read, RegFile.write]
    change (b.writeReg64 (.gpr 12) (if ConditionHolds .EQ b.pstate then
      b.readReg64 (.gpr 9) else b.readReg64 (.gpr 12))).advancePC = _
    rw [pstate, head, next]
    change (b.writeReg64 (.gpr 12) (if (flags candidate boundary).z then
      s.readReg64 (.gpr 9) else candidate)).advancePC = _
    rw [zeroFlag]
    by_cases h : candidate = boundary <;> simp [c, address, h]
  have count : c.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) := by
    simp [a, b, c, State.readReg64, State.writeReg64, State.advancePC, State.setPState,
      RegFile.read, RegFile.write]
  have effectDec : (program base).evalInst dec c = d := by
    change (c.writeReg64 (.gpr 13)
      (AddWithCarry64 (c.readReg64 (.gpr 13)) (~~~(1#64)) true).1).advancePC = _
    rw [subtractOne, count]
  have aPC : a.pc = base + 164 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have bPC : b.pc = base + 168 := by
    change a.pc + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.pc = base + 172 := by
    change b.pc + 4 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.pc = base + 176 := by
    change c.pc + 4 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have step1 := fetched image running ⟨40, by decide +kernel⟩ pc add (by decide +kernel)
  have step2 := fetched (state := a) image running ⟨41, by decide +kernel⟩ aPC check (by decide +kernel)
  have step3 := fetched (state := b) image running ⟨42, by decide +kernel⟩ bPC wrap (by decide +kernel)
  have step4 := fetched (state := c) image running ⟨43, by decide +kernel⟩ cPC dec (by decide +kernel)
  have step5 := fetched (state := d) image running ⟨44, by decide +kernel⟩ dPC (.b (-52)) (by decide +kernel)
  rw [effectAdd] at step1
  rw [effectCmp] at step2
  rw [effectWrap] at step3
  rw [effectDec] at step4
  change Step (program base) d (d.setPC (d.pc + (-52))) at step5
  rw [dPC, BitVec.add_assoc] at step5
  refine ⟨d.setPC (base + 124), .next step1 (.next step2 (.next step3 (.next step4 (.next step5 (.done _))))),
    rfl, rfl, ?_, ?_⟩
  · simp [d, State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write]
  · simp [d, c, address, boundary, candidate, State.readReg64, State.writeReg64, State.advancePC,
      State.setPC, RegFile.read, RegFile.write]

/-- The eligible-record time check loads the send timestamp and selects the
history cutoff only when that timestamp is strictly after the first RTT. -/
theorem ring_time_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 148) (readable : s.mem.canRead (s.readReg64 (.gpr 12) + 8) 8 = true) :
    let time := s.mem.read64 (s.readReg64 (.gpr 12) + 8)
    ∃ out, ScanSteps (program base) s out ∧ out.mem = s.mem ∧ out.status = .Running ∧
      out.readReg64 (.gpr 14) = time ∧
      out.pc = (if s.readReg64 (.gpr 11) < time then base + 188 else base + 160) := by
  dsimp only
  let time := s.mem.read64 (s.readReg64 (.gpr 12) + 8)
  let rtt := s.readReg64 (.gpr 11)
  let read := (s.writeReg64 (.gpr 14) time).advancePC
  let cmp := (read.setPState (flags time rtt)).advancePC
  let destination := if rtt < time then base + 188 else base + 160
  let load : Instr := .ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 12) 8)
  let check : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 14) (.gpr 11) .LSL 0
  have pcRead : read.pc = base + 152 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pcCmp : cmp.pc = base + 156 := by
    change read.pc + 4 = _
    rw [pcRead, BitVec.add_assoc]
    rfl
  have readStep := fetched image running ⟨37, by decide +kernel⟩ pc load (by decide +kernel)
  have cmpStep := fetched (state := read) image running ⟨38, by decide +kernel⟩ pcRead check (by decide +kernel)
  have jumpStep := fetched (state := cmp) image running ⟨39, by decide +kernel⟩ pcCmp (.bCond .HI 32) (by decide +kernel)
  have readEffect : (program base).evalInst load s = read := by
    change s.mem.canRead (s.regs.read 12#5 + 8#64) 8 = true at readable
    simp [load, read, time, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.readReg64, State.writeReg, readable]
  have cmpEffect : (program base).evalInst check read = cmp := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 14) (.gpr 11) .LSL 0) read = cmp
    rw [compare]
    simp [read, cmp, rtt, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have jumpEffect : (program base).evalInst (.bCond .HI 32) cmp = cmp.setPC destination := by
    change (if ConditionHolds .HI (flags time rtt) then cmp.setPC (cmp.pc + 32) else cmp.advancePC) = _
    rw [unsignedHigher]
    by_cases newer : rtt < time
    · simp only [newer, decide_true, if_true, destination, pcCmp, BitVec.add_assoc]
      rfl
    · simp only [newer, decide_false, Bool.false_eq_true, if_false, destination]
      change cmp.setPC (cmp.pc + 4) = _
      rw [pcCmp, BitVec.add_assoc]
      rfl
  rw [readEffect] at readStep
  rw [cmpEffect] at cmpStep
  rw [jumpEffect] at jumpStep
  refine ⟨cmp.setPC destination, .next readStep (.next cmpStep (.next jumpStep (.done _))),
    rfl, running, ?_, rfl⟩
  simp [cmp, read, time, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
    State.setPState, RegFile.read, RegFile.write]

/-- The fetched mask gate proceeds to the timestamp check exactly when both
the LIVE and ELICIT flags are set in the packed metadata word. -/
theorem ring_flag_gate (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 128)
    (readable : s.mem.canRead (s.readReg64 (.gpr 12) + 16) 8 = true) :
    let info := s.mem.read64 (s.readReg64 (.gpr 12) + 16)
    ∃ out, ScanSteps (program base) s out ∧ out.mem = s.mem ∧ out.status = .Running ∧
      out.pc = (if ((info >>> (24 : Nat)) &&& 3) = 3 then base + 148 else base + 160) := by
  dsimp only
  let info := s.mem.read64 (s.readReg64 (.gpr 12) + 16)
  let shifted := info >>> (24 : Nat)
  let matched := shifted &&& 3
  let read := (s.writeReg64 (.gpr 14) info).advancePC
  let shift := (read.writeReg64 (.gpr 14) shifted).advancePC
  let mask := (shift.writeReg64 (.gpr 14) matched).advancePC
  let cmp := (mask.setPState (flags matched 3)).advancePC
  let destination := if matched = 3 then base + 148 else base + 160
  let load : Instr := .ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 12) 16)
  let lsr : Instr := .bitfield .W64 .UBFM (.gpr 14) (.gpr 14) 24 63
  let keep : Instr := .logicalImm .W64 .AND (.gpr 14) (.gpr 14) 3
  let check : Instr := .addSubImm .W64 .SUBS .xzr (.gpr 14) 3 false
  have pcRead : read.pc = base + 132 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pcShift : shift.pc = base + 136 := by
    change read.pc + 4 = _
    rw [pcRead, BitVec.add_assoc]
    rfl
  have pcMask : mask.pc = base + 140 := by
    change shift.pc + 4 = _
    rw [pcShift, BitVec.add_assoc]
    rfl
  have pcCmp : cmp.pc = base + 144 := by
    change mask.pc + 4 = _
    rw [pcMask, BitVec.add_assoc]
    rfl
  have r := fetched image running ⟨32, by decide +kernel⟩ pc load (by decide +kernel)
  have a := fetched (state := read) image running ⟨33, by decide +kernel⟩ pcRead lsr (by decide +kernel)
  have b := fetched (state := shift) image running ⟨34, by decide +kernel⟩ pcShift keep (by decide +kernel)
  have c := fetched (state := mask) image running ⟨35, by decide +kernel⟩ pcMask check (by decide +kernel)
  have d := fetched (state := cmp) image running ⟨36, by decide +kernel⟩ pcCmp (.bCond .NE 16) (by decide +kernel)
  have rEffect : (program base).evalInst load s = read := by
    change s.mem.canRead (s.regs.read 12#5 + 16#64) 8 = true at readable
    simp [load, read, info, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.readReg64, State.writeReg, readable]
  have aEffect : (program base).evalInst lsr read = shift := by
    simp [lsr, shift, read, shifted, Program.evalInst, execInstWithSvc, evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
      State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have bEffect : (program base).evalInst keep shift = mask := by
    simp [keep, mask, shift, matched, Program.evalInst, execInstWithSvc, evalLogical, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have cEffect : (program base).evalInst check mask = cmp := by
    have value : mask.readReg64 (.gpr 14) = matched := by
      simp [mask, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
    change (mask.setPState (flags (mask.readReg64 (.gpr 14)) 3)).advancePC = _
    rw [value]
  have dEffect : (program base).evalInst (.bCond .NE 16) cmp = cmp.setPC destination := by
    change (if !(flags matched 3).z then cmp.setPC (cmp.pc + 16) else cmp.advancePC) = _
    rw [zeroFlag]
    by_cases ok : matched = 3
    · simp only [ok, decide_true, Bool.not_true, Bool.false_eq_true, if_false, destination, if_true]
      change cmp.setPC (cmp.pc + 4) = _
      rw [pcCmp, BitVec.add_assoc]
      rfl
    · simp only [ok, decide_false, Bool.not_false, if_true, destination, if_false, pcCmp, BitVec.add_assoc]
      rfl
  rw [rEffect] at r
  rw [aEffect] at a
  rw [bEffect] at b
  rw [cEffect] at c
  rw [dEffect] at d
  exact ⟨cmp.setPC destination, .next r (.next a (.next b (.next c (.next d (.done _))))),
    rfl, running, rfl⟩

end Quic.HistoryReserve.ARM64
