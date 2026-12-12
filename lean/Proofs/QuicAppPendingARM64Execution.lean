import Proofs.QuicAppPendingARM64Exit

namespace Quic.AppPending.ARM64

open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def site (base : Word) (index : Nat) : Word :=
  base + BitVec.ofNat 64 (4 * index)

def Loaded (base : Word) (mem : Memory) : Prop :=
  ∀ index : Fin words.length,
    let pc := site base index.val
    pc.toNat % 4 = 0 ∧ mem.canExec pc 4 = true ∧ mem.read32 pc = words[index.val]

theorem fetch_site {base : Word} {mem : Memory} (loaded : Loaded base mem)
    (index : Fin words.length) :
    (program base).fetchMem mem (site base index.val) = decode words[index.val] := by
  obtain ⟨aligned, executable, word⟩ := loaded index
  change (if false then none else if _ then none else if !_ then none else _) = _
  change (site base index.val).toNat % 4 = 0 at aligned
  simp [aligned, executable, word]

/-- Each intermediate state is reached by an instruction fetched from the
current executable memory. The return address delimits the helper's execution. -/
inductive Path (base stop : Word) : List Word → State → State → Prop where
  | done (s : State) : Path base stop [] s s
  | step {s t u : State} {pcs : List Word}
      (inside : s.pc ≠ stop) (effect : Step (program base) s t)
      (rest : Path base stop pcs t u) : Path base stop (s.pc :: pcs) s u

theorem Path.append {base stop : Word} {s t u : State} {first rest : List Word}
    (a : Path base stop first s t) (b : Path base stop rest t u) :
    Path base stop (first ++ rest) s u := by
  induction a with
  | done => exact b
  | step inside effect _ ih => exact .step inside effect (ih b)

theorem Path.exact {base stop : Word} {s t : State} {pcs : List Word}
    (path : Path base stop pcs s t) : ExactSteps (program base) pcs.length s t := by
  induction path with
  | done => exact .done _
  | step _ exec _ ih => exact .next exec ih

theorem path_step {base stop : Word} {s t u : State} {pcs : List Word}
    {index : Fin words.length} {instruction : Instr} (pc : s.pc = site base index.val)
    (inside : site base index.val ≠ stop) (loaded : Loaded base s.mem)
    (running : s.status = .Running) (decoded : decode words[index.val] = some instruction)
    (evaluated : (program base).evalInst instruction s = t)
    (tail : Path base stop pcs t u) : Path base stop (site base index.val :: pcs) s u := by
  have fetched : (program base).fetchMem s.mem s.pc = some instruction :=
    pc ▸ (fetch_site loaded index).trans decoded
  rw [← pc]
  exact .step (pc ▸ inside) (evaluated ▸ Step.exec running fetched) tail

set_option linter.unusedSimpArgs false

private theorem loadWord (p : Program) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

private theorem addWord (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) + s.readReg64 (.gpr b))).advancePC := by
  have addResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addResult]

private theorem advance (base : Word) (index : Nat) (s : State)
    (current : s.pc = site base index) :
    s.advancePC = s.setPC (site base (index + 1)) := by
  simp [State.advancePC, State.setPC, site, current, Nat.mul_succ, BitVec.ofNat_add,
    BitVec.add_assoc]

private theorem advance_branch (base : Word) (s : State) (pc : s.pc = site base 3) :
    (program base).evalInst (.cbz .W64 false (.gpr 2) 32) s =
      s.setPC (site base (if s.readReg64 (.gpr 2) = 0 then 11 else 4)) := by
  by_cases h : s.readReg64 (.gpr 2#5) = 0#64
  · simp [Program.evalInst, execInstWithSvc, State.readReg, h, pc, site, BitVec.add_assoc]
  · simp [Program.evalInst, execInstWithSvc, State.readReg, h, advance base 3 s pc]

/-- The fetched prologue reads the two selector words and computes the portable
connection address. Mode zero jumps directly to the control checks. -/
theorem fetched_prologue (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 0) (inside : ∀ i < words.length, site base i ≠ stop)
    (offsetRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (modeRead : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    let connection := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x1)
    let mode := s.mem.read64 (s.readReg64 .x2)
    ∃ t, Path base stop ([0, 1, 2, 3].map (site base)) s t ∧
      t.pc = site base (if mode = 0 then 11 else 4) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = connection ∧
      t.readReg64 .x2 = mode ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      (∀ r : BitVec 5, r ≥ 4 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro connection mode
  let q1 := (s.writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))).setPC (site base 1)
  let q2 := (q1.writeReg64 .x1 connection).setPC (site base 2)
  let q3 := (q2.writeReg64 .x2 mode).setPC (site base 3)
  let t := q3.setPC (site base (if mode = 0 then 11 else 4))
  have in0 : 0 < words.length := by decide +kernel
  have in1 : 1 < words.length := by decide +kernel
  have in2 : 2 < words.length := by decide +kernel
  have in3 : 3 < words.length := by decide +kernel
  have op0 : (program base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .x1 0)) s = q1 := by
    have permit : s.mem.canRead (s.readReg64 (.gpr 1) + 0) 8 = true := by simpa using offsetRead
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = q1
    rw [loadWord _ _ _ _ _ permit]
    simpa [q1] using advance base 0 (s.writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))) entry
  have op1 : (program base).evalInst (.addSubShift .W64 .ADD .x1 .x0 .x1 .LSL 0) q1 = q2 := by
    rw [addWord]
    exact advance base 1 _ rfl
  have op2 : (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x2 0)) q2 = q3 := by
    have permit : q2.mem.canRead (q2.readReg64 (.gpr 2) + 0) 8 = true := by
      simpa using modeRead
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) q2 = q3
    rw [loadWord _ _ _ _ _ permit]
    simpa [q3, mode] using advance base 2 (q2.writeReg64 .x2 mode) rfl
  have op3 : (program base).evalInst (.cbz .W64 false .x2 32) q3 = t :=
    advance_branch base q3 rfl
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact path_step (index := ⟨0, in0⟩) entry (inside 0 in0) loaded running (by change decode words[0]! = _; decide +kernel) op0 <|
      path_step (index := ⟨1, in1⟩) rfl (inside 1 in1) loaded running (by change decode words[1]! = _; decide +kernel) op1 <|
      path_step (index := ⟨2, in2⟩) rfl (inside 2 in2) loaded running (by change decode words[2]! = _; decide +kernel) op2 <|
      path_step (index := ⟨3, in3⟩) rfl (inside 3 in3) loaded running (by change decode words[3]! = _; decide +kernel) op3 <|
      .done _
  · intro r ge
    have h1 : r ≠ 1#5 := by bv_omega
    have h2 : r ≠ 2#5 := by bv_omega
    simp [t, q3, q2, q1, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x1, Reg.x2, h1, h2]

private theorem compareImm (base : Word) (s : State) (r : BitVec 5) (v : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr r) v false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr r)) (~~~v.zeroExtend 64) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64]

private theorem compareImmZero (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private theorem andImm (base : Word) (s : State) (r : BitVec 5) (mask : Word) :
    (program base).evalInst (.logicalImm .W64 .AND (.gpr r) (.gpr r) mask) s =
      (s.writeReg64 (.gpr r) (s.readReg64 (.gpr r) &&& mask)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg, State.readReg]

private theorem branchNE (base : Word) (s : State) (i j : Nat) (off : Word)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond .NE off) s =
      s.setPC (site base (if s.pstate.z then i + 1 else j)) := by
  cases flag : s.pstate.z
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flag, pc, site,
      BitVec.add_assoc, target]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flag, advance base i s pc]

private def compareTwo (s : State) : State :=
  s.setPState (AddWithCarry64 (s.readReg64 (.gpr 9)) (~~~(2 : Word)) true).2

/-- Nonzero mode reaches the control checks only when the connection is active
and its Application space can transmit. The rejected branch reaches the
zero-output suffix while preserving all state memory. -/
theorem fetched_gate (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 4) (inside : ∀ i < words.length, site base i ≠ stop)
    (stateRead : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true)
    (keysRead : s.mem.canRead (s.readReg64 .x1 + 1336) 8 = true) :
    let active := s.mem.read64 (s.readReg64 .x1 + 8) == 2
    let tx := s.mem.read64 (s.readReg64 .x1 + 1336) &&& 6 == 2
    let sites := [4, 5, 6] ++ if active then [7, 8, 9, 10] else []
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if active && tx then 11 else 69) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 9 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro active tx sites
  let q5 := (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x1 + 8))).setPC (site base 5)
  let q6 := (compareTwo q5).setPC (site base 6)
  let q7 := q6.setPC (site base (if active then 7 else 69))
  have z6 : q6.pstate.z = active := by
    change (AddWithCarry64 (q5.readReg64 (.gpr 9)) (~~~(2 : Word)) true).2.z = active
    rw [compareImmZero]
    rfl
  have op4 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) s = q5 := by
    rw [loadWord (program base) s 9 1 8 stateRead]
    exact advance base 4 _ entry
  have op5 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) q5 = q6 := by
    rw [compareImm]
    exact advance base 5 _ rfl
  have op6 : (program base).evalInst (.bCond .NE 252) q6 = q7 := by
    rw [branchNE base q6 6 69 252 rfl (by decide +kernel), z6]
  have start : Path base stop ([4, 5, 6].map (site base)) s q7 := by
    have in4 : 4 < words.length := by decide +kernel
    have in5 : 5 < words.length := by decide +kernel
    have in6 : 6 < words.length := by decide +kernel
    exact path_step (index := ⟨4, in4⟩) entry (inside 4 in4) loaded running
      (by change decode words[4]! = _; decide +kernel) op4 <|
      path_step (index := ⟨5, in5⟩) rfl (inside 5 in5) loaded running
        (by change decode words[5]! = _; decide +kernel) op5 <|
      path_step (index := ⟨6, in6⟩) rfl (inside 6 in6) loaded running
        (by change decode words[6]! = _; decide +kernel) op6 <| .done _
  cases verdict : active
  · refine ⟨q7, ?_, ?_, running, rfl, rfl, rfl, ?_⟩
    · simpa only [sites, verdict, Bool.false_eq_true, if_false, List.append_nil] using start
    · simp [q7, State.setPC, verdict]
    · intro r hn
      change r ≠ 9#5 at hn
      simp [q7, q6, q5, compareTwo, State.setPC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, hn]
  have pc7 : q7.pc = site base 7 := by simp [q7, State.setPC, verdict]
  let keys := s.mem.read64 (s.readReg64 .x1 + 1336)
  let q8 := (q7.writeReg64 (.gpr 9) keys).setPC (site base 8)
  let q9 := (q8.writeReg64 (.gpr 9) (keys &&& 6)).setPC (site base 9)
  let q10 := (compareTwo q9).setPC (site base 10)
  let t := q10.setPC (site base (if tx then 11 else 69))
  have z10 : q10.pstate.z = tx := by
    change (AddWithCarry64 (q9.readReg64 (.gpr 9)) (~~~(2 : Word)) true).2.z = tx
    rw [compareImmZero]
    rfl
  have op7 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 1336)) q7 = q8 := by
    rw [loadWord _ _ _ _ _ (show q7.mem.canRead (q7.readReg64 (.gpr 1) + 1336) 8 = true from keysRead)]
    exact advance base 7 _ pc7
  have op8 : (program base).evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 6) q8 = q9 := by
    rw [andImm]
    exact advance base 8 _ rfl
  have op9 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) q9 = q10 := by
    rw [compareImm]
    exact advance base 9 _ rfl
  have op10 : (program base).evalInst (.bCond .NE 236) q10 = t := by
    rw [branchNE base q10 10 69 236 rfl (by decide +kernel), z10]
  have tail : Path base stop ([7, 8, 9, 10].map (site base)) q7 t := by
    have in7 : 7 < words.length := by decide +kernel
    have in8 : 8 < words.length := by decide +kernel
    have in9 : 9 < words.length := by decide +kernel
    have in10 : 10 < words.length := by decide +kernel
    exact path_step (index := ⟨7, in7⟩) pc7 (inside 7 in7) loaded running
      (by change decode words[7]! = _; decide +kernel) op7 <|
      path_step (index := ⟨8, in8⟩) rfl (inside 8 in8) loaded running
        (by change decode words[8]! = _; decide +kernel) op8 <|
      path_step (index := ⟨9, in9⟩) rfl (inside 9 in9) loaded running
        (by change decode words[9]! = _; decide +kernel) op9 <|
      path_step (index := ⟨10, in10⟩) rfl (inside 10 in10) loaded running
        (by change decode words[10]! = _; decide +kernel) op10 <| .done _
  refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, ?_⟩
  · simpa only [sites, verdict, if_true, List.map_append] using start.append tail
  · simp [t, State.setPC, verdict]
  · intro r hn
    change r ≠ 9#5 at hn
    simp [t, q10, q9, q8, q7, q6, q5, compareTwo, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, hn]

private theorem moveWord (base : Word) (s : State) (r : BitVec 5) (v : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr r) v 0) s =
      (s.writeReg64 (.gpr r) (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

private def testFlags (a : Word) : PState := { n := a.msb, z := a == 0, c := false, v := false }

private theorem testShift (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ANDS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (testFlags (s.readReg64 (.gpr a) &&& s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, State.writeReg,
    State.readReg, shiftVal, shift64, testFlags, State.writeReg64, RegFile.write, Reg.xzr]

private def sentinelFlags (a : Word) : PState := (AddWithCarry64 a 1 false).2

private theorem sentinelZero (a : Word) : (sentinelFlags a).z = (a == -1) := by
  change ((AddWithCarry64 a 1 false).1 == 0) = _
  have result : (AddWithCarry64 a 1 false).1 = a + 1 := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private theorem cmpSentinel (base : Word) (s : State) (r : BitVec 5) :
    (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr r) 1 false) s =
      (s.setPState (sentinelFlags (s.readReg64 (.gpr r)))).advancePC := rfl

/-- Queued connection work takes the nonzero exit. Otherwise the fetched
instructions establish the stream-table base and load the first slot index. -/
theorem fetched_controls (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 11) (inside : ∀ i < words.length, site base i ≠ stop)
    (flagsRead : s.mem.canRead (s.readReg64 .x1 + 72) 8 = true)
    (retireRead : s.mem.canRead (s.readReg64 .x1 + 224) 8 = true)
    (tableRead : s.mem.canRead (s.readReg64 .x0 + 928) 8 = true)
    (headRead : s.mem.canRead (s.readReg64 .x1 + 2184) 8 = true) :
    let table := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 928)
    let head := s.mem.read64 (s.readReg64 .x1 + 2184)
    let flags := (s.mem.read64 (s.readReg64 .x1 + 72) &&& 0x61c0) != 0
    let retire := s.mem.read64 (s.readReg64 .x1 + 224) != -1
    let sites := [11, 12, 13, 14] ++
      (if flags then [] else [15, 16, 17] ++ if retire then [] else [18, 19, 20, 21])
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if flags || retire then 65 else 22) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      ((flags || retire) = false →
        t.readReg64 .x0 = table ∧ t.readReg64 (.gpr 9) = head ∧ t.readReg64 (.gpr 4) = 352) ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 4 → r ≠ 9 → r ≠ 10 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro table head flags retire sites
  let q12 := (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x1 + 72))).setPC (site base 12)
  let q13 := (q12.writeReg64 (.gpr 10) 0x61c0).setPC (site base 13)
  let q14 := (q13.setPState (testFlags (q13.readReg64 (.gpr 9) &&& 0x61c0))).setPC (site base 14)
  let q15 := q14.setPC (site base (if flags then 65 else 15))
  have op11 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 72)) s = q12 := by
    rw [loadWord (program base) s 9 1 72 flagsRead]
    exact advance base 11 _ entry
  have op12 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 0x61c0 0) q12 = q13 := by
    rw [moveWord]
    exact advance base 12 _ rfl
  have op13 : (program base).evalInst (.logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0) q13 = q14 := by
    rw [testShift]
    exact advance base 13 _ rfl
  have op14 : (program base).evalInst (.bCond .NE 204) q14 = q15 := by
    rw [branchNE base q14 14 65 204 rfl (by decide +kernel)]
    have z14 : q14.pstate.z = !flags := by
      change ((s.mem.read64 (s.readReg64 .x1 + 72) &&& 0x61c0) == 0) = _
      simp [flags, bne]
    rw [z14]
    unfold q15
    cases flags <;> rfl
  have initial : Path base stop ([11, 12, 13, 14].map (site base)) s q15 := by
    have in11 : 11 < words.length := by decide +kernel
    have in12 : 12 < words.length := by decide +kernel
    have in13 : 13 < words.length := by decide +kernel
    have in14 : 14 < words.length := by decide +kernel
    exact path_step (index := ⟨11, in11⟩) entry (inside 11 in11) loaded running
        (by change decode words[11]! = _; decide +kernel) op11 <|
      path_step (index := ⟨12, in12⟩) rfl (inside 12 in12) loaded running
        (by change decode words[12]! = _; decide +kernel) op12 <|
      path_step (index := ⟨13, in13⟩) rfl (inside 13 in13) loaded running
        (by change decode words[13]! = _; decide +kernel) op13 <|
      path_step (index := ⟨14, in14⟩) rfl (inside 14 in14) loaded running
        (by change decode words[14]! = _; decide +kernel) op14 <|
      .done _
  by_cases f : flags = true
  · refine ⟨q15, ?_, ?_, running, rfl, rfl, rfl, by simp [f], ?_⟩
    · simpa [sites, f] using initial
    · simp [q15, State.setPC, f]
    · intro r _ _ h9 h10
      change r ≠ 9#5 at h9
      change r ≠ 10#5 at h10
      simp [q15, q14, q13, q12, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h9, h10]
  have pc15 : q15.pc = site base 15 := by simp [q15, State.setPC, f]
  let q16 := (q15.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x1 + 224))).setPC (site base 16)
  let q17 := (q16.setPState (sentinelFlags (q16.readReg64 (.gpr 9)))).setPC (site base 17)
  let q18 := q17.setPC (site base (if retire then 65 else 18))
  have op15 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 224)) q15 = q16 := by
    rw [loadWord (program base) q15 9 1 224 retireRead]
    exact advance base 15 _ pc15
  have op16 : (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) q16 = q17 := by
    rw [cmpSentinel]
    exact advance base 16 _ rfl
  have op17 : (program base).evalInst (.bCond .NE 192) q17 = q18 := by
    rw [branchNE base q17 17 65 192 rfl (by decide +kernel)]
    change q17.setPC (site base (if (sentinelFlags (q16.readReg64 (.gpr 9))).z then 18 else 65)) = _
    rw [sentinelZero]
    have isRetired : (q16.readReg64 (.gpr 9) == -1) = !retire := by
      change (s.mem.read64 (s.readReg64 .x1 + 224) == -1) = _
      simp [retire, bne]
    rw [isRetired]
    unfold q18
    cases retire <;> rfl
  have second : Path base stop ([15, 16, 17].map (site base)) q15 q18 := by
    have in15 : 15 < words.length := by decide +kernel
    have in16 : 16 < words.length := by decide +kernel
    have in17 : 17 < words.length := by decide +kernel
    exact path_step (index := ⟨15, in15⟩) pc15 (inside 15 in15) loaded running
        (by change decode words[15]! = _; decide +kernel) op15 <|
      path_step (index := ⟨16, in16⟩) rfl (inside 16 in16) loaded running
        (by change decode words[16]! = _; decide +kernel) op16 <|
      path_step (index := ⟨17, in17⟩) rfl (inside 17 in17) loaded running
        (by change decode words[17]! = _; decide +kernel) op17 <|
      .done _
  have f0 : flags = false := Bool.eq_false_iff.mpr f
  by_cases r : retire = true
  · refine ⟨q18, ?_, ?_, running, rfl, rfl, rfl, by simp [r], ?_⟩
    · simpa [sites, f, r] using initial.append second
    · simp [q18, State.setPC, r]
    · intro reg _ _ h9 h10
      change reg ≠ 9#5 at h9
      change reg ≠ 10#5 at h10
      simp [q18, q17, q16, q15, q14, q13, q12, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h9, h10]
  have pc18 : q18.pc = site base 18 := by simp [q18, State.setPC, r]
  let q19 := (q18.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 928))).setPC (site base 19)
  let q20 := (q19.writeReg64 .x0 table).setPC (site base 20)
  let q21 := (q20.writeReg64 (.gpr 9) head).setPC (site base 21)
  let t := (q21.writeReg64 (.gpr 4) 352).setPC (site base 22)
  have op18 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 928)) q18 = q19 := by
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 928)) q18 = q19
    rw [loadWord (program base) q18 9 0 928 tableRead]
    exact advance base 18 _ pc18
  have op19 : (program base).evalInst (.addSubShift .W64 .ADD .x0 .x0 (.gpr 9) .LSL 0) q19 = q20 := by
    rw [addWord]
    exact advance base 19 _ rfl
  have op20 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 2184)) q20 = q21 := by
    rw [loadWord (program base) q20 9 1 2184 headRead]
    exact advance base 20 _ rfl
  have op21 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 352 0) q21 = t := by
    rw [moveWord]
    exact advance base 21 _ rfl
  have last : Path base stop ([18, 19, 20, 21].map (site base)) q18 t := by
    have in18 : 18 < words.length := by decide +kernel
    have in19 : 19 < words.length := by decide +kernel
    have in20 : 20 < words.length := by decide +kernel
    have in21 : 21 < words.length := by decide +kernel
    exact path_step (index := ⟨18, in18⟩) pc18 (inside 18 in18) loaded running
        (by change decode words[18]! = _; decide +kernel) op18 <|
      path_step (index := ⟨19, in19⟩) rfl (inside 19 in19) loaded running
        (by change decode words[19]! = _; decide +kernel) op19 <|
      path_step (index := ⟨20, in20⟩) rfl (inside 20 in20) loaded running
        (by change decode words[20]! = _; decide +kernel) op20 <|
      path_step (index := ⟨21, in21⟩) rfl (inside 21 in21) loaded running
        (by change decode words[21]! = _; decide +kernel) op21 <|
      .done _
  have r0 : retire = false := Bool.eq_false_iff.mpr r
  refine ⟨t, ?_, by simp [t, State.setPC, f0, r0], running, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  · simpa only [sites, f, r, if_false, List.map_append, List.append_assoc] using
      initial.append (second.append last)
  · intro reg h0 h4 h9 h10
    change reg ≠ 0#5 at h0
    change reg ≠ 4#5 at h4
    change reg ≠ 9#5 at h9
    change reg ≠ 10#5 at h10
    simp [t, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, h0, h4, h9, h10]

private theorem branchEQ (base : Word) (s : State) (i j : Nat) (off : Word)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond .EQ off) s =
      s.setPC (site base (if s.pstate.z then j else i + 1)) := by
  cases flag : s.pstate.z
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flag, advance base i s pc]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flag, pc, site,
      BitVec.add_assoc, target]

private theorem sentinelBranch (base : Word) (s : State) (source jump : Nat) (off : Word)
    (r : BitVec 5) (pc : s.pc = site base source)
    (target : BitVec.ofNat 64 (4 * source) + off = BitVec.ofNat 64 (4 * jump)) :
    (program base).evalInst (.bCond .EQ off)
      (s.setPState (sentinelFlags (s.readReg64 (.gpr r)))) =
        (s.setPState (sentinelFlags (s.readReg64 (.gpr r)))).setPC
          (site base (if s.readReg64 (.gpr r) = -1 then jump else source + 1)) := by
  rw [branchEQ base (s.setPState (sentinelFlags (s.readReg64 (.gpr r))))
    source jump off pc target]
  change (s.setPState _).setPC (site base (if (sentinelFlags _).z then jump else source + 1)) = _
  simp [sentinelZero] <;> rfl

/-- The loop exits on the sentinel. A valid index produces its record address,
loads the next slot, and bypasses records without an assigned stream ID. -/
theorem fetched_slot (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 22) (inside : ∀ i < words.length, site base i ≠ stop)
    (stride : s.readReg64 (.gpr 4) = 352)
    (nextRead : s.readReg64 (.gpr 9) ≠ -1 →
      s.mem.canRead (s.readReg64 .x0 + s.readReg64 (.gpr 9) * 352 + 24) 8 = true)
    (idRead : s.readReg64 (.gpr 9) ≠ -1 →
      s.mem.canRead (s.readReg64 .x0 + s.readReg64 (.gpr 9) * 352 + 32) 8 = true) :
    let index := s.readReg64 (.gpr 9)
    let slot := s.readReg64 .x0 + index * 352
    let next := s.mem.read64 (slot + 24)
    let id := s.mem.read64 (slot + 32)
    let sites := if index = -1 then [22, 23] else [22, 23, 24, 25, 26, 27, 28]
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if index = -1 then 69 else if id = -1 then 22 else 29) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (index ≠ -1 → t.readReg64 (.gpr 9) = next ∧ t.readReg64 (.gpr 10) = slot) ∧
      (∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → r ≠ 11 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro index slot next id sites
  let q23 := (s.setPState (sentinelFlags index)).setPC (site base 23)
  let q24 := q23.setPC (site base (if index = -1 then 69 else 24))
  have op22 : (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) s = q23 := by
    rw [cmpSentinel]
    exact advance base 22 _ entry
  have op23 : (program base).evalInst (.bCond .EQ 184) q23 = q24 := by
    simpa only [q23, q24, State.setPState, State.setPC] using
      sentinelBranch base (s.setPC (site base 23)) 23 69 184 9 rfl (by decide +kernel)
  have initial : Path base stop ([22, 23].map (site base)) s q24 := by
    have in22 : 22 < words.length := by decide +kernel
    have in23 : 23 < words.length := by decide +kernel
    exact path_step (index := ⟨22, in22⟩) entry (inside 22 in22) loaded running
        (by change decode words[22]! = _; decide +kernel) op22 <|
      path_step (index := ⟨23, in23⟩) rfl (inside 23 in23) loaded running
        (by change decode words[23]! = _; decide +kernel) op23 <|
      .done _
  by_cases none : index = -1
  · exact ⟨q24, by simpa [sites, none] using initial, by simp [q24, State.setPC, none],
      running, rfl, rfl, rfl, fun h => False.elim (h none), fun _ _ _ _ => rfl⟩
  have pc24 : q24.pc = site base 24 := by
    change site base (if index = -1 then 69 else 24) = _
    rw [if_neg none]
  let q25 := (q24.writeReg64 (.gpr 10) slot).setPC (site base 25)
  let q26 := (q25.writeReg64 (.gpr 9) next).setPC (site base 26)
  let q27 := (q26.writeReg64 (.gpr 11) id).setPC (site base 27)
  let q28 := (q27.setPState (sentinelFlags id)).setPC (site base 28)
  let t := q28.setPC (site base (if id = -1 then 22 else 29))
  have op24 : (program base).evalInst (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 4) .x0) q24 = q25 := by
    change (q24.writeReg64 (.gpr 10)
      (q24.readReg64 .x0 + q24.readReg64 (.gpr 9) * q24.readReg64 (.gpr 4))).advancePC = q25
    rw [show q24.readReg64 (.gpr 4) = 352 from stride]
    exact advance base 24 _ pc24
  have op25 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 24)) q25 = q26 := by
    rw [loadWord (program base) q25 9 10 24 (nextRead none)]
    exact advance base 25 _ rfl
  have op26 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 32)) q26 = q27 := by
    rw [loadWord (program base) q26 11 10 32 (idRead none)]
    exact advance base 26 _ rfl
  have op27 : (program base).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 11) 1 false) q27 = q28 := by
    rw [cmpSentinel]
    exact advance base 27 _ rfl
  have op28 : (program base).evalInst (.bCond .EQ (-24)) q28 = t := by
    simpa only [q28, t, State.setPState, State.setPC] using
      sentinelBranch base (q27.setPC (site base 28)) 28 22 (-24) 11 rfl (by decide +kernel)
  have selected : Path base stop ([24, 25, 26, 27, 28].map (site base)) q24 t := by
    have in24 : 24 < words.length := by decide +kernel
    have in25 : 25 < words.length := by decide +kernel
    have in26 : 26 < words.length := by decide +kernel
    have in27 : 27 < words.length := by decide +kernel
    have in28 : 28 < words.length := by decide +kernel
    exact path_step (index := ⟨24, in24⟩) pc24 (inside 24 in24) loaded running
        (by change decode words[24]! = _; decide +kernel) op24 <|
      path_step (index := ⟨25, in25⟩) rfl (inside 25 in25) loaded running
        (by change decode words[25]! = _; decide +kernel) op25 <|
      path_step (index := ⟨26, in26⟩) rfl (inside 26 in26) loaded running
        (by change decode words[26]! = _; decide +kernel) op26 <|
      path_step (index := ⟨27, in27⟩) rfl (inside 27 in27) loaded running
        (by change decode words[27]! = _; decide +kernel) op27 <|
      path_step (index := ⟨28, in28⟩) rfl (inside 28 in28) loaded running
        (by change decode words[28]! = _; decide +kernel) op28 <|
      .done _
  refine ⟨t, ?_, ?_, running, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  · simpa only [sites, none, if_false] using initial.append selected
  · change site base (if id = -1 then 22 else 29) = _
    rw [if_neg none]
  · intro r h9 h10 h11
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    change r ≠ 11#5 at h11
    simp [t, q28, q27, q26, q25, q24, q23, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h9, h10, h11]

private theorem testImm (base : Word) (s : State) (r : BitVec 5) (mask : Word) :
    (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr r) mask) s =
      (s.setPState (testFlags (s.readReg64 (.gpr r) &&& mask))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg,
    State.readReg, testFlags, State.writeReg64, RegFile.write, Reg.xzr]

private theorem branchZero (base : Word) (s : State) (i j : Nat) (off : Word) (r : BitVec 5)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.cbz .W64 false (.gpr r) off) s =
      s.setPC (site base (if s.readReg64 (.gpr r) = 0 then j else i + 1)) := by
  by_cases h : s.readReg64 (.gpr r) = 0#64
  · simp [Program.evalInst, execInstWithSvc, State.readReg, h, pc, site, BitVec.add_assoc, target]
  · simp [Program.evalInst, execInstWithSvc, State.readReg, h, advance base i s pc]

/-- RESET_STREAM and STOP_SENDING take the pending exit in either mode. Other
streams continue with their flags in the register shared by the mode branches. -/
theorem fetched_stream_control (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 29) (inside : ∀ i < words.length, site base i ≠ stop)
    (flagsRead : s.mem.canRead (s.readReg64 (.gpr 10) + 48) 8 = true) :
    let flags := s.mem.read64 (s.readReg64 (.gpr 10) + 48)
    let control := flags &&& 0x600 != 0
    let mode := s.readReg64 .x2
    let sites := if control then [29, 30, 31] else [29, 30, 31, 32]
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if control then 65 else if mode = 0 then 53 else 33) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      t.readReg64 (.gpr 11) = flags ∧
      (∀ r : BitVec 5, r ≠ 11 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro flags control mode sites
  let q30 := (s.writeReg64 (.gpr 11) flags).setPC (site base 30)
  let q31 := (q30.setPState (testFlags (flags &&& 0x600))).setPC (site base 31)
  let q32 := q31.setPC (site base (if control then 65 else 32))
  have op29 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 48)) s = q30 := by
    rw [loadWord (program base) s 11 10 48 flagsRead]
    exact advance base 29 _ entry
  have op30 : (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 11) 0x600) q30 = q31 := by
    rw [testImm]
    exact advance base 30 _ rfl
  have op31 : (program base).evalInst (.bCond .NE 136) q31 = q32 := by
    rw [branchNE base q31 31 65 136 rfl (by decide +kernel)]
    have z31 : q31.pstate.z = !control := by
      change (flags &&& 0x600 == 0) = _
      simp [control, bne]
    rw [z31]
    unfold q32
    cases control <;> rfl
  have initial : Path base stop ([29, 30, 31].map (site base)) s q32 := by
    have in29 : 29 < words.length := by decide +kernel
    have in30 : 30 < words.length := by decide +kernel
    have in31 : 31 < words.length := by decide +kernel
    exact path_step (index := ⟨29, in29⟩) entry (inside 29 in29) loaded running
      (by change decode words[29]! = _; decide +kernel) op29 <|
      path_step (index := ⟨30, in30⟩) rfl (inside 30 in30) loaded running
        (by change decode words[30]! = _; decide +kernel) op30 <|
      path_step (index := ⟨31, in31⟩) rfl (inside 31 in31) loaded running
        (by change decode words[31]! = _; decide +kernel) op31 <| .done _
  have keeps (r : BitVec 5) (hn : r ≠ 11#5) :
      q32.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [q32, q31, q30, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, hn]
  cases h : control
  · have pc32 : q32.pc = site base 32 := by simp [q32, State.setPC, h]
    let t := q32.setPC (site base (if mode = 0 then 53 else 33))
    have op32 : (program base).evalInst (.cbz .W64 false .x2 84) q32 = t := by
      exact branchZero base q32 32 53 84 2 pc32 (by decide +kernel)
    have in32 : 32 < words.length := by decide +kernel
    have last : Path base stop [site base 32] q32 t :=
      path_step (index := ⟨32, in32⟩) pc32 (inside 32 in32) loaded running
        (by change decode words[32]! = _; decide +kernel) op32 (.done _)
    refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, rfl, keeps⟩
    simpa [sites, h] using initial.append last
  · refine ⟨q32, ?_, ?_, running, rfl, rfl, rfl, rfl, keeps⟩
    · simpa [sites, h] using initial
    · simp [q32, State.setPC, h]

end Quic.AppPending.ARM64
