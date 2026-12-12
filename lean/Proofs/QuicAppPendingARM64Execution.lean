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

private theorem bitBranch (base : Word) (s : State) (i j : Nat) (off : Word) (r : BitVec 5)
    (bit : Nat) (sense : Bool) (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.tbz .W32 sense (.gpr r) bit off) s =
      s.setPC (site base (if (s.readReg64 (.gpr r)).getLsbD bit == sense then j else i + 1)) := by
  by_cases h : (s.readReg64 (.gpr r)).getLsbD bit = sense
  · simp [Program.evalInst, execInstWithSvc, h, pc, site, BitVec.add_assoc, target]
  · simp [Program.evalInst, execInstWithSvc, h, advance base i s pc]

/-- Strict mode tests MAX_STREAM_DATA against the receive-side flag, then
skips permanently reset send sides before reaching the lost-byte count. -/
theorem fetched_strict_flags (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 33) (inside : ∀ i < words.length, site base i ≠ stop) :
    let flags := s.readReg64 (.gpr 11)
    let eligible := flags.getLsbD 12 && !flags.getLsbD 8
    let reset := flags.getLsbD 11
    let sites := 33 :: ((if flags.getLsbD 12 then [34] else []) ++ if eligible then [] else [35])
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if eligible then 65 else if reset then 22 else 36) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.regs = s.regs ∧ t.vregs = s.vregs := by
  intro flags eligible reset sites
  let q := s.setPC (site base (if flags.getLsbD 12 then 34 else 35))
  have op33 : (program base).evalInst (.tbz .W32 false (.gpr 11) 12 8) s = q := by
    rw [bitBranch base s 33 35 8 11 12 false entry (by decide +kernel)]
    unfold q
    change s.setPC (site base (if flags.getLsbD 12 == false then 35 else 34)) = _
    cases flags.getLsbD 12 <;> rfl
  have in33 : 33 < words.length := by decide +kernel
  have first : Path base stop [site base 33] s q :=
    path_step (index := ⟨33, in33⟩) entry (inside 33 in33) loaded running
      (by change decode words[33]! = _; decide +kernel) op33 (.done _)
  have last (u : State) (pc : u.pc = site base 35) (mem : u.mem = s.mem)
      (live : u.status = .Running) (regs : u.regs = s.regs) :
      Path base stop [site base 35] u (u.setPC (site base (if reset then 22 else 36))) := by
    have in35 : 35 < words.length := by decide +kernel
    have effect : (program base).evalInst (.tbz .W32 true (.gpr 11) 11 (-52)) u =
        u.setPC (site base (if reset then 22 else 36)) := by
      rw [bitBranch base u 35 22 (-52) 11 11 true pc (by decide +kernel)]
      have same : u.readReg64 (.gpr 11) = flags := by
        simp [State.readReg64, regs, flags]
      rw [same]
      simp [reset] <;> rfl
    exact path_step (index := ⟨35, in35⟩) pc (inside 35 in35) (mem.symm ▸ loaded) live
      (by change decode words[35]! = _; decide +kernel) effect (.done _)
  cases msd : flags.getLsbD 12
  · have pc35 : q.pc = site base 35 := by simp only [q, State.setPC, msd, Bool.false_eq_true, if_false, if_true]
    let t := q.setPC (site base (if reset then 22 else 36))
    refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, rfl⟩
    · simpa only [sites, eligible, msd, Bool.false_and, Bool.false_eq_true, if_false, List.nil_append, List.map_cons, List.map_nil] using first.append (last q pc35 rfl running rfl)
    · simp only [t, State.setPC, eligible, msd, Bool.false_and, Bool.false_eq_true, if_false]
  have pc34 : q.pc = site base 34 := by simp only [q, State.setPC, msd, Bool.false_eq_true, if_false, if_true]
  let u := q.setPC (site base (if flags.getLsbD 8 then 35 else 65))
  have op34 : (program base).evalInst (.tbz .W32 false (.gpr 11) 8 124) q = u := by
    rw [bitBranch base q 34 65 124 11 8 false pc34 (by decide +kernel)]
    unfold u
    change q.setPC (site base (if flags.getLsbD 8 == false then 65 else 35)) = _
    cases flags.getLsbD 8 <;> rfl
  have in34 : 34 < words.length := by decide +kernel
  have second : Path base stop [site base 34] q u :=
    path_step (index := ⟨34, in34⟩) pc34 (inside 34 in34) loaded running
      (by change decode words[34]! = _; decide +kernel) op34 (.done _)
  cases closed : flags.getLsbD 8
  · refine ⟨u, ?_, ?_, running, rfl, rfl, rfl, rfl⟩
    · simpa only [sites, eligible, msd, closed, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, if_false, if_true, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append] using first.append second
    · simp only [u, State.setPC, eligible, msd, closed, Bool.not_false, Bool.and_true, Bool.false_eq_true, if_false, if_true]
  have pc35 : u.pc = site base 35 := by simp only [u, State.setPC, closed, if_true]
  let t := u.setPC (site base (if reset then 22 else 36))
  refine ⟨t, ?_, ?_, running, rfl, rfl, rfl, rfl⟩
  · simpa only [sites, eligible, msd, closed, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, if_false, if_true, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.cons_append] using first.append (second.append (last u pc35 rfl running rfl))
  · simp only [t, State.setPC, eligible, msd, closed, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

/-- The final FIN check accepts precisely FIN_WANT with FIN_SENT clear. -/
theorem fetched_fin (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 62) (inside : ∀ i < words.length, site base i ≠ stop) :
    let fin := s.readReg64 (.gpr 11) &&& 0x30 == 0x10
    ∃ t, Path base stop ([62, 63, 64].map (site base)) s t ∧
      t.pc = site base (if fin then 65 else 22) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 11 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro fin
  let bits := s.readReg64 (.gpr 11) &&& 0x30
  let q63 := (s.writeReg64 (.gpr 11) bits).setPC (site base 63)
  let q64 := (q63.setPState (AddWithCarry64 bits (~~~(0x10 : Word)) true).2).setPC (site base 64)
  let t := q64.setPC (site base (if fin then 65 else 22))
  have op62 : (program base).evalInst (.logicalImm .W64 .AND (.gpr 11) (.gpr 11) 0x30) s = q63 := by
    rw [andImm]
    exact advance base 62 _ entry
  have op63 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0x10 false) q63 = q64 := by
    rw [compareImm]
    exact advance base 63 _ rfl
  have z64 : q64.pstate.z = fin := compareImmZero bits 0x10
  have op64 : (program base).evalInst (.bCond .NE (-168)) q64 = t := by
    rw [branchNE base q64 64 22 (-168) rfl (by decide +kernel), z64]
  have in62 : 62 < words.length := by decide +kernel
  have in63 : 63 < words.length := by decide +kernel
  have in64 : 64 < words.length := by decide +kernel
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, ?_⟩
  · exact path_step (index := ⟨62, in62⟩) entry (inside 62 in62) loaded running
      (by change decode words[62]! = _; decide +kernel) op62 <|
      path_step (index := ⟨63, in63⟩) rfl (inside 63 in63) loaded running
        (by change decode words[63]! = _; decide +kernel) op63 <|
      path_step (index := ⟨64, in64⟩) rfl (inside 64 in64) loaded running
        (by change decode words[64]! = _; decide +kernel) op64 <| .done _
  · intro r hn
    change r ≠ 11#5 at hn
    simp [t, q64, q63, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, hn]

private def cmpRegFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem carry_unsigned (a b : Word) : (cmpRegFlags a b).c = decide (b ≤ a) := by
  have aBound := a.isLt
  have bBound := b.isLt
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.le_def]
  omega

private theorem compareReg (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (cmpRegFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, cmpRegFlags]

private theorem condBranch (base : Word) (s : State) (i j : Nat) (off : Word) (cond : CondCode)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond cond off) s =
      s.setPC (site base (if ConditionHolds cond s.pstate then j else i + 1)) := by
  cases flag : ConditionHolds cond s.pstate
  · simp [Program.evalInst, execInstWithSvc, flag, advance base i s pc]
  · simp [Program.evalInst, execInstWithSvc, flag, pc, site, BitVec.add_assoc, target]

private theorem condLT (a b : Word) : ConditionHolds .CC (cmpRegFlags a b) = decide (a < b) := by
  simp only [ConditionHolds, carry_unsigned]
  by_cases h : a < b
  · have ge : ¬ b ≤ a := by simp only [BitVec.lt_def, BitVec.le_def] at *; omega
    simp [h, ge]
  · have ge : b ≤ a := by simp only [BitVec.lt_def, BitVec.le_def] at *; omega
    simp [h, ge]

private theorem loadByte (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) ((s.mem.read8 (s.readReg64 (.gpr b) + off)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg,
    State.writeReg32, BitVec.setWidth_setWidth]

private theorem branchByteNonzero (base : Word) (s : State) (i j : Nat) (off : Word) (r : BitVec 5)
    (value : BitVec 8) (contents : s.readReg64 (.gpr r) = value.zeroExtend 64)
    (pc : s.pc = site base i) (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.cbz .W32 true (.gpr r) off) s =
      s.setPC (site base (if value = 0 then i + 1 else j)) := by
  have read : s.readReg32 (.gpr r) = value.zeroExtend 32 := by
    change (s.readReg64 (.gpr r)).setWidth 32 = _
    rw [contents]
    simp [BitVec.setWidth_setWidth]
  by_cases z : value = 0#8
  · simp [Program.evalInst, execInstWithSvc, State.readReg, read, z, advance base i s pc]
  · have nonzero : value.setWidth 64 ≠ 0#64 := by
      intro eq
      apply z
      simpa using congrArg (BitVec.setWidth 8) eq
    simp [Program.evalInst, execInstWithSvc, State.readReg, read, nonzero, pc, site, BitVec.add_assoc,
      target, z, bne]

private def lostSite (heuristic : Bool) : Nat := if heuristic then 56 else 36

theorem fetched_lost_count (base stop : Word) (s : State) (heuristic : Bool)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base (lostSite heuristic)) (inside : ∀ i < words.length, site base i ≠ stop)
    (countRead : s.mem.canRead (s.readReg64 (.gpr 10) + 128) 1 = true) :
    let index := lostSite heuristic
    let count := s.mem.read8 (s.readReg64 (.gpr 10) + 128)
    ∃ t, Path base stop ([index, index + 1].map (site base)) s t ∧
      t.pc = site base (if count = 0 then index + 2 else 65) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 12 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro index count
  let q := (s.writeReg64 (.gpr 12) (count.zeroExtend 64)).setPC (site base (index+1))
  let t := q.setPC (site base (if count = 0 then index + 2 else 65))
  let delta : Word := if heuristic then 32 else 112
  have op0 : (program base).evalInst (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) s = q := by
    rw [loadByte]
    · exact advance base index _ entry
    · exact countRead
  have op1 : (program base).evalInst (.cbz .W32 true (.gpr 12) delta) q = t := by
    rw [branchByteNonzero base q (index+1) 65 delta 12 count rfl rfl
      (by cases heuristic <;> decide +kernel)]
  have in0 : index < words.length := by cases heuristic <;> decide +kernel
  have in1 : index + 1 < words.length := by cases heuristic <;> decide +kernel
  have dec0 : decode ((words[index]!)) =
      some (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) := by
    cases heuristic <;> decide +kernel
  have dec1 : decode ((words[index+1]!)) = some (.cbz .W32 true (.gpr 12) delta) := by
    cases heuristic <;> decide +kernel
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, ?_⟩
  · exact path_step (index := ⟨index, in0⟩) entry (inside _ in0) loaded running
      (by simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem in0,
        Option.getD_some] using dec0) op0 <|
      path_step (index := ⟨index+1, in1⟩) rfl (inside _ in1) loaded running
        (by simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem in1,
        Option.getD_some] using dec1) op1 <| .done _
  · intro r hn
    change r ≠ 12#5 at hn
    simp [t, q, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, hn]

private def sentSite (heuristic : Bool) : Nat := if heuristic then 58 else 38

theorem fetched_stream_sent (base stop : Word) (s : State) (heuristic : Bool)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base (sentSite heuristic)) (inside : ∀ i < words.length, site base i ≠ stop)
    (sentRead : s.mem.canRead (s.readReg64 (.gpr 10) + 104) 8 = true)
    (writtenRead : s.mem.canRead (s.readReg64 (.gpr 10) + 96) 8 = true) :
    let index := sentSite heuristic
    let sent := s.mem.read64 (s.readReg64 (.gpr 10) + 104)
    let written := s.mem.read64 (s.readReg64 (.gpr 10) + 96)
    ∃ t, Path base stop ([index, index + 1, index + 2].map (site base)) s t ∧
      t.pc = site base (index + 3) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      t.readReg64 (.gpr 12) = sent ∧ t.readReg64 (.gpr 13) = written ∧
      t.pstate = cmpRegFlags sent written ∧
      (∀ r : BitVec 5, r ≠ 12 → r ≠ 13 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro index sent written
  let q := (s.writeReg64 (.gpr 12) sent).setPC (site base (index+1))
  let u := (q.writeReg64 (.gpr 13) written).setPC (site base (index+2))
  let t := (u.setPState (cmpRegFlags sent written)).setPC (site base (index+3))
  have op0 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) s = q := by
    rw [loadWord (program base) s 12 10 104 sentRead]
    exact advance base index _ entry
  have op1 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) q = u := by
    rw [loadWord (program base) q 13 10 96 writtenRead]
    exact advance base (index+1) _ rfl
  have op2 : (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) u = t := by
    rw [compareReg]
    exact advance base (index+2) _ rfl
  have in0 : index < words.length := by cases heuristic <;> decide +kernel
  have in1 : index + 1 < words.length := by cases heuristic <;> decide +kernel
  have in2 : index + 2 < words.length := by cases heuristic <;> decide +kernel
  have dec0 : decode ((words[index]!)) =
      some (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) := by
    cases heuristic <;> decide +kernel
  have dec1 : decode ((words[index+1]!)) =
      some (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) := by
    cases heuristic <;> decide +kernel
  have dec2 : decode ((words[index+2]!)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) := by
    cases heuristic <;> decide +kernel
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact path_step (index := ⟨index, in0⟩) entry (inside _ in0) loaded running
      (by simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem in0,
        Option.getD_some] using dec0) op0 <|
      path_step (index := ⟨index+1, in1⟩) rfl (inside _ in1) loaded running
        (by simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem in1,
        Option.getD_some] using dec1) op1 <|
      path_step (index := ⟨index+2, in2⟩) rfl (inside _ in2) loaded running
        (by simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem in2,
        Option.getD_some] using dec2) op2 <| .done _
  · intro r h12 h13
    change r ≠ 12#5 at h12
    change r ≠ 13#5 at h13
    simp [t, u, q, State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read,
      RegFile.write, h12, h13]

theorem fetched_heuristic_flags (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 53) (inside : ∀ i < words.length, site base i ≠ stop) :
    let immediate := s.readReg64 (.gpr 11) &&& 0x1080 != 0
    ∃ t, Path base stop ([53, 54, 55].map (site base)) s t ∧
      t.pc = site base (if immediate then 65 else 56) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 12 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro immediate
  let q54 := (s.writeReg64 (.gpr 12) 0x1080).setPC (site base 54)
  let q55 := (q54.setPState (testFlags (s.readReg64 (.gpr 11) &&& 0x1080))).setPC (site base 55)
  let t := q55.setPC (site base (if immediate then 65 else 56))
  have op53 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 12) 0x1080 0) s = q54 := by
    rw [moveWord]
    exact advance base 53 _ entry
  have op54 : (program base).evalInst (.logicalShift .W64 .ANDS .xzr (.gpr 11) (.gpr 12) .LSL 0) q54 = q55 := by
    rw [testShift]
    exact advance base 54 _ rfl
  have op55 : (program base).evalInst (.bCond .NE 40) q55 = t := by
    rw [branchNE base q55 55 65 40 rfl (by decide +kernel)]
    have z55 : q55.pstate.z = !immediate := by
      change (s.readReg64 (.gpr 11) &&& 0x1080 == 0) = _
      simp [immediate, bne]
    rw [z55]
    unfold t
    cases immediate <;> rfl
  have in53 : 53 < words.length := by decide +kernel
  have in54 : 54 < words.length := by decide +kernel
  have in55 : 55 < words.length := by decide +kernel
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, ?_⟩
  · exact path_step (index := ⟨53, in53⟩) entry (inside 53 in53) loaded running
      (by change decode words[53]! = _; decide +kernel) op53 <|
      path_step (index := ⟨54, in54⟩) rfl (inside 54 in54) loaded running
        (by change decode words[54]! = _; decide +kernel) op54 <|
      path_step (index := ⟨55, in55⟩) rfl (inside 55 in55) loaded running
        (by change decode words[55]! = _; decide +kernel) op55 <| .done _
  · intro r hn
    change r ≠ 12#5 at hn
    simp [t, q55, q54, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, hn]

private theorem cmp_reg_branch_lt (base : Word) (s : State) (i j : Nat) (off : Word)
    (a b : Word) (flags : s.pstate = cmpRegFlags a b) (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond .CC off) s =
      s.setPC (site base (if a < b then j else i + 1)) := by
  rw [condBranch base s i j off .CC pc target, flags, condLT]
  by_cases h : a < b <;> simp [h]

/-- Delayed ACK piggybacking needs only an optimistic indication that an
assigned stream can contribute a control, lost data, new data or FIN frame. -/
theorem fetched_heuristic_work (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 53) (inside : ∀ i < words.length, site base i ≠ stop)
    (countRead : s.mem.canRead (s.readReg64 (.gpr 10) + 128) 1 = true)
    (sentRead : s.mem.canRead (s.readReg64 (.gpr 10) + 104) 8 = true)
    (writtenRead : s.mem.canRead (s.readReg64 (.gpr 10) + 96) 8 = true) :
    let flags := s.readReg64 (.gpr 11)
    let lost := s.mem.read8 (s.readReg64 (.gpr 10) + 128)
    let sent := s.mem.read64 (s.readReg64 (.gpr 10) + 104)
    let written := s.mem.read64 (s.readReg64 (.gpr 10) + 96)
    let pending := flags &&& 0x1080 != 0 || lost != 0 ||
      decide (sent < written) || flags &&& 0x30 == 0x10
    ∃ pcs t, Path base stop pcs s t ∧ pcs.length ≤ 12 ∧
      t.pc = site base (if pending then 65 else 22) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 11 → r ≠ 12 → r ≠ 13 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro flags lost sent written pending
  obtain ⟨q, hQ, pcQ, liveQ, memQ, spQ, vecQ, regsQ⟩ :=
    fetched_heuristic_flags base stop s loaded running entry inside
  by_cases ctl : flags &&& 0x1080 != 0
  · refine ⟨_, q, hQ, by change 3 ≤ 12; decide, ?_, liveQ, memQ, spQ, vecQ, fun r _ n12 _ => regsQ r n12⟩
    rw [show pending = true by simp only [pending, ctl, Bool.true_or]]
    exact pcQ.trans (by rw [if_pos ctl]; rfl)
  have codeQ : Loaded base q.mem := memQ.symm ▸ loaded
  have headQ : q.pc = site base 56 := pcQ.trans (by rw [if_neg ctl])
  have slotQ := regsQ 10 (by decide)
  have countQ : q.mem.canRead (q.readReg64 (.gpr 10) + 128) 1 = true := by
    rw [slotQ, memQ]
    exact countRead
  obtain ⟨u, hU, pcU, liveU, memU, spU, vecU, regsU⟩ :=
    fetched_lost_count base stop q true codeQ liveQ headQ inside countQ
  have knownLost : q.mem.read8 (q.readReg64 (.gpr 10) + 128) = lost := by
    rw [slotQ, memQ]
  rw [knownLost] at pcU
  have frameU (r : BitVec 5) (neq : r ≠ 12) : u.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (regsU r neq).trans (regsQ r neq)
  by_cases nzLost : lost ≠ 0
  · refine ⟨_, u, hQ.append hU, by change 5 ≤ 12; decide, ?_, liveU, memU.trans memQ, spU.trans spQ,
      vecU.trans vecQ, fun r _ n12 _ => frameU r n12⟩
    have bLost : (lost != 0) = true := by
      change (Bool.not (lost == 0#8)) = true
      have neg : (lost == 0#8) = false := beq_eq_false_iff_ne.mpr nzLost
      rw [neg]
      rfl
    rw [show pending = true by simp only [pending, bLost, Bool.or_true, Bool.true_or]]
    exact pcU.trans (by rw [if_neg nzLost]; rfl)
  have hasLost : lost = 0 := Classical.byContradiction nzLost
  have codeU : Loaded base u.mem := memU.symm ▸ codeQ
  have headU : u.pc = site base 58 := pcU.trans (by rw [if_pos hasLost]; rfl)
  have slotU := frameU 10 (by decide)
  have wordU (offset : Word) (permit : s.mem.canRead (s.readReg64 (.gpr 10) + offset) 8 = true) :
      u.mem.canRead (u.readReg64 (.gpr 10) + offset) 8 = true := by
    rwa [slotU, memU, memQ]
  obtain ⟨v, hV, pcV, liveV, memV, spV, vecV, _, _, nzcvV, regsV⟩ :=
    fetched_stream_sent base stop u true codeU liveU headU inside (wordU 104 sentRead) (wordU 96 writtenRead)
  have cmpV : v.pstate = cmpRegFlags sent written := by
    rw [nzcvV, slotU, memU, memQ]
  let w := v.setPC (site base (if sent < written then 65 else 62))
  have op61 : (program base).evalInst (.bCond .CC 16) v = w :=
    cmp_reg_branch_lt base v 61 65 16 sent written cmpV pcV (by decide +kernel)
  have codeV : Loaded base v.mem := memV.symm ▸ codeU
  have in61 : 61 < words.length := by decide +kernel
  have hW : Path base stop [site base 61] v w :=
    path_step (index := ⟨61, in61⟩) pcV (inside 61 in61) codeV liveV
      (by change decode words[61]! = _; decide +kernel) op61 (.done _)
  have frameW (r : BitVec 5) (n12 : r ≠ 12) (n13 : r ≠ 13) :
      w.readReg64 (.gpr r) = s.readReg64 (.gpr r) := (regsV r n12 n13).trans (frameU r n12)
  have pre := hQ.append (hU.append (hV.append hW))
  by_cases new : sent < written
  · refine ⟨_, w, pre, by change 9 ≤ 12; decide, ?_, liveV, memV.trans (memU.trans memQ),
      spV.trans (spU.trans spQ), vecV.trans (vecU.trans vecQ), fun r _ n12 n13 => frameW r n12 n13⟩
    rw [show pending = true by simp [pending, new]]
    change site base (if sent < written then 65 else 62) = _
    rw [if_pos new]
    rfl
  have pcW : w.pc = site base 62 := by
    change site base (if sent < written then 65 else 62) = _
    rw [if_neg new]
  obtain ⟨t, hT, pcT, liveT, memT, spT, vecT, regsT⟩ :=
    fetched_fin base stop w codeV liveV pcW inside
  have flagsW : w.readReg64 (.gpr 11) = flags := frameW 11 (by decide) (by decide)
  rw [flagsW] at pcT
  refine ⟨_, t, pre.append hT, by change 12 ≤ 12; decide, ?_, liveT, memT.trans (memV.trans (memU.trans memQ)),
    spT.trans (spV.trans (spU.trans spQ)), vecT.trans (vecV.trans (vecU.trans vecQ)), ?_⟩
  · have noCtl : (flags &&& 0x1080 != 0) = false := Bool.eq_false_iff.mpr ctl
    have onlyFin : pending = (flags &&& 0x30 == 0x10) := by
      unfold pending
      rw [noCtl]
      simp [hasLost, new]
    rw [onlyFin]
    exact pcT
  · intro r n11 n12 n13
    exact (regsT r n11).trans (frameW r n12 n13)

theorem fetched_strict_sent (base stop : Word) (s : State) (sent written : Word)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 41) (inside : ∀ i < words.length, site base i ≠ stop)
    (compared : s.pstate = cmpRegFlags sent written) :
    let sites := 41 :: if sent = written then [] else [42]
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if sent = written then 51 else if written < sent then 22 else 43) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.regs = s.regs ∧ t.vregs = s.vregs := by
  intro sites
  let q := s.setPC (site base (if sent = written then 51 else 42))
  have op41 : (program base).evalInst (.bCond .EQ 40) s = q := by
    rw [branchEQ base s 41 51 40 entry (by decide +kernel), compared]
    change s.setPC (site base (if (AddWithCarry64 sent (~~~written) true).2.z then 51 else 42)) = _
    rw [compareImmZero]
    simp [q]
  have in41 : 41 < words.length := by decide +kernel
  have hQ : Path base stop [site base 41] s q :=
    path_step (index := ⟨41, in41⟩) entry (inside 41 in41) loaded running
      (by change decode words[41]! = _; decide +kernel) op41 (.done _)
  by_cases eq : sent = written
  · exact ⟨q, by simpa [sites, eq] using hQ, by simp [q, State.setPC, eq], running, rfl, rfl, rfl, rfl⟩
  have pcQ : q.pc = site base 42 := by simp [q, State.setPC, eq]
  let t := q.setPC (site base (if written < sent then 22 else 43))
  have op42 : (program base).evalInst (.bCond .HI (-80)) q = t := by
    rw [condBranch base q 42 22 (-80) .HI pcQ (by decide +kernel)]
    change q.setPC (site base (if ConditionHolds .HI s.pstate then 22 else 43)) = _
    rw [compared]
    have hi : ConditionHolds .HI (cmpRegFlags sent written) = decide (written < sent) := by
      have zero : (cmpRegFlags sent written).z = false := by
        change (AddWithCarry64 sent (~~~written) true).2.z = false
        rw [compareImmZero]
        exact beq_eq_false_iff_ne.mpr eq
      simp only [ConditionHolds, carry_unsigned, zero, Bool.not_false, Bool.and_true]
      have same : written ≤ sent ↔ written < sent := by
        simp only [BitVec.le_def, BitVec.lt_def]
        have neq : sent.toNat ≠ written.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
        omega
      simp [same]
    rw [hi]
    simp [t]
  have in42 : 42 < words.length := by decide +kernel
  have hT : Path base stop [site base 42] q t :=
    path_step (index := ⟨42, in42⟩) pcQ (inside 42 in42) loaded running
      (by change decode words[42]! = _; decide +kernel) op42 (.done _)
  exact ⟨t, by simpa [sites, eq] using hQ.append hT, by simp [t, State.setPC, eq],
    running, rfl, rfl, rfl, rfl⟩

theorem fetched_strict_lost_fin (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 51) (inside : ∀ i < words.length, site base i ≠ stop) :
    let lostFin := (s.readReg64 (.gpr 11)).getLsbD 7
    let sites := 51 :: if lostFin then [] else [52]
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if lostFin then 65 else 62) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.regs = s.regs ∧ t.vregs = s.vregs := by
  intro lostFin sites
  let q := s.setPC (site base (if lostFin then 65 else 52))
  have op51 : (program base).evalInst (.tbz .W32 true (.gpr 11) 7 56) s = q := by
    rw [bitBranch base s 51 65 56 11 7 true entry (by decide +kernel)]
    unfold q
    change s.setPC (site base (if (lostFin == true) then 65 else 52)) = _
    cases lostFin <;> rfl
  have in51 : 51 < words.length := by decide +kernel
  have hQ : Path base stop [site base 51] s q :=
    path_step (index := ⟨51, in51⟩) entry (inside 51 in51) loaded running
      (by change decode words[51]! = _; decide +kernel) op51 (.done _)
  cases h : lostFin
  · have pcQ : q.pc = site base 52 := by simp [q, State.setPC, h]
    let t := q.setPC (site base 62)
    have op52 : (program base).evalInst (.b 40) q = t := by
      change q.setPC (q.pc + 40) = _
      rw [pcQ]
      simp [t, site, BitVec.add_assoc]
    have in52 : 52 < words.length := by decide +kernel
    have hT : Path base stop [site base 52] q t :=
      path_step (index := ⟨52, in52⟩) pcQ (inside 52 in52) loaded running
        (by change decode words[52]! = _; decide +kernel) op52 (.done _)
    exact ⟨t, by simpa [sites, h] using hQ.append hT, rfl, running, rfl, rfl, rfl, rfl⟩
  · exact ⟨q, by simpa [sites, h] using hQ, by simp [q, State.setPC, h], running, rfl, rfl, rfl, rfl⟩

/-- At this point new bytes are waiting. Both stream and connection flow
credit are required, with either exhausted limit returning to the scan. -/
theorem fetched_strict_credit (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 43) (inside : ∀ i < words.length, site base i ≠ stop)
    (streamLimitRead : s.mem.canRead (s.readReg64 (.gpr 10) + 120) 8 = true)
    (connSentRead : s.mem.canRead (s.readReg64 .x1 + 2120) 8 = true)
    (connLimitRead : s.mem.canRead (s.readReg64 .x1 + 2112) 8 = true) :
    let streamSent := s.readReg64 (.gpr 12)
    let streamLimit := s.mem.read64 (s.readReg64 (.gpr 10) + 120)
    let connSent := s.mem.read64 (s.readReg64 .x1 + 2120)
    let connLimit := s.mem.read64 (s.readReg64 .x1 + 2112)
    let sites := [43, 44, 45] ++
      if streamSent < streamLimit then [46, 47, 48, 49] ++
        (if connSent < connLimit then [] else [50]) else []
    ∃ t, Path base stop (sites.map (site base)) s t ∧
      t.pc = site base (if streamSent < streamLimit ∧ connSent < connLimit then 65 else 22) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 12 → r ≠ 13 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro streamSent streamLimit connSent connLimit sites
  let q44 := (s.writeReg64 (.gpr 13) streamLimit).setPC (site base 44)
  let q45 := (q44.setPState (cmpRegFlags streamSent streamLimit)).setPC (site base 45)
  let q46 := q45.setPC (site base (if streamSent < streamLimit then 46 else 22))
  have op43 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 120)) s = q44 := by
    rw [loadWord (program base) s 13 10 120 streamLimitRead]
    exact advance base 43 _ entry
  have op44 : (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) q44 = q45 := by
    rw [compareReg]
    exact advance base 44 _ rfl
  have op45 : (program base).evalInst (.bCond .CS (-92)) q45 = q46 := by
    rw [condBranch base q45 45 22 (-92) .CS rfl (by decide +kernel)]
    change q45.setPC (site base (if (cmpRegFlags streamSent streamLimit).c then 22 else 46)) = _
    rw [carry_unsigned]
    by_cases avail : streamSent < streamLimit
    · have ge : ¬ streamLimit ≤ streamSent := by simp only [BitVec.le_def, BitVec.lt_def] at *; omega
      simp [q46, avail, ge]
    · have ge : streamLimit ≤ streamSent := by simp only [BitVec.le_def, BitVec.lt_def] at *; omega
      simp [q46, avail, ge]
  have start : Path base stop ([43, 44, 45].map (site base)) s q46 := by
    have in43 : 43 < words.length := by decide +kernel
    have in44 : 44 < words.length := by decide +kernel
    have in45 : 45 < words.length := by decide +kernel
    exact path_step (index := ⟨43, in43⟩) entry (inside 43 in43) loaded running
        (by change decode words[43]! = _; decide +kernel) op43 <|
      path_step (index := ⟨44, in44⟩) rfl (inside 44 in44) loaded running
        (by change decode words[44]! = _; decide +kernel) op44 <|
      path_step (index := ⟨45, in45⟩) rfl (inside 45 in45) loaded running
        (by change decode words[45]! = _; decide +kernel) op45 <|
      .done _
  by_cases unavailable : ¬ streamSent < streamLimit
  · refine ⟨q46, by simpa [sites, unavailable] using start,
      by simp [q46, State.setPC, unavailable], running, rfl, rfl, rfl, ?_⟩
    intro r _ n13
    change r ≠ 13#5 at n13
    simp [q46, q45, q44, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, n13]
  have credit : streamSent < streamLimit := Classical.byContradiction unavailable
  have pc46 : q46.pc = site base 46 := by simp [q46, State.setPC, credit]
  let q47 := (q46.writeReg64 (.gpr 12) connSent).setPC (site base 47)
  let q48 := (q47.writeReg64 (.gpr 13) connLimit).setPC (site base 48)
  let q49 := (q48.setPState (cmpRegFlags connSent connLimit)).setPC (site base 49)
  let q50 := q49.setPC (site base (if connSent < connLimit then 65 else 50))
  have op46 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 1) 2120)) q46 = q47 := by
    rw [loadWord (program base) q46 12 1 2120 connSentRead]
    exact advance base 46 _ pc46
  have op47 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 1) 2112)) q47 = q48 := by
    rw [loadWord (program base) q47 13 1 2112 connLimitRead]
    exact advance base 47 _ rfl
  have op48 : (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) q48 = q49 := by
    rw [compareReg]
    exact advance base 48 _ rfl
  have op49 : (program base).evalInst (.bCond .CC 64) q49 = q50 :=
    cmp_reg_branch_lt base q49 49 65 64 connSent connLimit rfl rfl (by decide +kernel)
  have second : Path base stop ([46, 47, 48, 49].map (site base)) q46 q50 := by
    have in46 : 46 < words.length := by decide +kernel
    have in47 : 47 < words.length := by decide +kernel
    have in48 : 48 < words.length := by decide +kernel
    have in49 : 49 < words.length := by decide +kernel
    exact path_step (index := ⟨46, in46⟩) pc46 (inside 46 in46) loaded running
        (by change decode words[46]! = _; decide +kernel) op46 <|
      path_step (index := ⟨47, in47⟩) rfl (inside 47 in47) loaded running
        (by change decode words[47]! = _; decide +kernel) op47 <|
      path_step (index := ⟨48, in48⟩) rfl (inside 48 in48) loaded running
        (by change decode words[48]! = _; decide +kernel) op48 <|
      path_step (index := ⟨49, in49⟩) rfl (inside 49 in49) loaded running
        (by change decode words[49]! = _; decide +kernel) op49 <|
      .done _
  have keeps (r : BitVec 5) (n12 : r ≠ 12#5) (n13 : r ≠ 13#5) :
      q50.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [q50, q49, q48, q47, q46, q45, q44, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, n12, n13]
  by_cases avail : connSent < connLimit
  · exact ⟨q50, by simpa [sites, credit, avail] using start.append second,
      by simp [q50, State.setPC, credit, avail], running, rfl, rfl, rfl, keeps⟩
  have pc50 : q50.pc = site base 50 := by simp [q50, State.setPC, avail]
  let t := q50.setPC (site base 22)
  have op50 : (program base).evalInst (.b (-112)) q50 = t := by
    change q50.setPC (q50.pc + (-112)) = _
    rw [pc50]
    simp [t, site, BitVec.add_assoc]
  have in50 : 50 < words.length := by decide +kernel
  have last : Path base stop [site base 50] q50 t :=
    path_step (index := ⟨50, in50⟩) pc50 (inside 50 in50) loaded running
      (by change decode words[50]! = _; decide +kernel) op50 (.done _)
  exact ⟨t, by simpa [sites, credit, avail] using start.append (second.append last),
    by simp [t, State.setPC, avail], running, rfl, rfl, rfl, keeps⟩

private def StreamFrame (s t : State) : Prop :=
  t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    ∀ r : BitVec 5, r ≠ 11 → r ≠ 12 → r ≠ 13 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

private theorem StreamFrame.trans {a b c : State} (first : StreamFrame a b) (rest : StreamFrame b c) :
    StreamFrame a c :=
  ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.1.trans first.2.2.1,
    rest.2.2.2.1.trans first.2.2.2.1,
    fun r p q h => (rest.2.2.2.2 r p q h).trans (first.2.2.2.2 r p q h)⟩

theorem fetched_sendable_work (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 33) (inside : ∀ i < words.length, site base i ≠ stop)
    (countRead : s.mem.canRead (s.readReg64 (.gpr 10) + 128) 1 = true)
    (sentRead : s.mem.canRead (s.readReg64 (.gpr 10) + 104) 8 = true)
    (writtenRead : s.mem.canRead (s.readReg64 (.gpr 10) + 96) 8 = true)
    (streamLimitRead : s.mem.canRead (s.readReg64 (.gpr 10) + 120) 8 = true)
    (connSentRead : s.mem.canRead (s.readReg64 .x1 + 2120) 8 = true)
    (connLimitRead : s.mem.canRead (s.readReg64 .x1 + 2112) 8 = true) :
    let flags := s.readReg64 (.gpr 11)
    let lost := s.mem.read8 (s.readReg64 (.gpr 10) + 128)
    let sent := s.mem.read64 (s.readReg64 (.gpr 10) + 104)
    let written := s.mem.read64 (s.readReg64 (.gpr 10) + 96)
    let streamLimit := s.mem.read64 (s.readReg64 (.gpr 10) + 120)
    let connSent := s.mem.read64 (s.readReg64 .x1 + 2120)
    let connLimit := s.mem.read64 (s.readReg64 .x1 + 2112)
    let eligible := flags.getLsbD 12 && !flags.getLsbD 8
    let reset := flags.getLsbD 11
    let finish := flags.getLsbD 7 || flags &&& 0x30 == 0x10
    let pending := eligible || (!reset && (lost != 0 ||
      (if sent = written then finish else decide (sent < written ∧
        sent < streamLimit ∧ connSent < connLimit))))
    ∃ pcs t, Path base stop pcs s t ∧ pcs.length ≤ 18 ∧
      t.pc = site base (if pending then 65 else 22) ∧ StreamFrame s t := by
  intro flags lost sent written streamLimit connSent connLimit eligible reset finish pending
  obtain ⟨q, hQ, pcQ, liveQ, memQ, spQ, regsQ, vecQ⟩ :=
    fetched_strict_flags base stop s loaded running entry inside
  change Path base stop ((33 ::
    ((if flags.getLsbD 12 then [34] else []) ++ if eligible then [] else [35])).map (site base)) s q at hQ
  change q.pc = site base (if eligible then 65 else if reset then 22 else 36) at pcQ
  have frameQ : StreamFrame s q :=
    ⟨liveQ.trans running.symm, memQ, spQ, vecQ, by intro r _ _ _; simp [State.readReg64, regsQ]⟩
  have fQ : q.readReg64 (.gpr 11) = flags := by simp [State.readReg64, regsQ, flags]
  have boundQ : (List.map (site base) (33 ::
      ((if flags.getLsbD 12 then [34] else []) ++ if eligible then [] else [35]))).length ≤ 3 := by
    simp only [List.length_map, List.length_cons, List.length_append]
    split <;> split <;> decide
  cases hEligible : eligible
  case true =>
    refine ⟨_, q, hQ, by omega, ?_, frameQ⟩
    rw [show pending = true by simp only [pending, hEligible, Bool.true_or]]
    simpa only [hEligible, if_true] using pcQ
  cases hReset : reset
  case true =>
    refine ⟨_, q, hQ, by omega, ?_, frameQ⟩
    rw [show pending = false by simp only [pending, hEligible, hReset, Bool.not_true,
      Bool.false_and, Bool.false_or]]
    simpa only [hEligible, hReset, Bool.false_eq_true, if_false, if_true] using pcQ
  change q.pc = site base (if eligible then 65 else if reset then 22 else 36) at pcQ
  have headQ : q.pc = site base 36 := by
    simpa only [hEligible, hReset, Bool.false_eq_true, if_false] using pcQ
  have slotQ := frameQ.2.2.2.2 10 (by decide) (by decide) (by decide)
  have loadQ : Loaded base q.mem := memQ.symm ▸ loaded
  have readQ : q.mem.canRead (q.readReg64 (.gpr 10) + 128) 1 = true := by rwa [memQ, slotQ]
  obtain ⟨u, hU, pcU, liveU, memU, spU, vecU, regsU⟩ :=
    fetched_lost_count base stop q false loadQ liveQ headQ inside readQ
  rw [memQ, slotQ] at pcU
  have frameU : StreamFrame s u := frameQ.trans
    ⟨liveU.trans liveQ.symm, memU, spU, vecU, fun r _ n12 _ => regsU r n12⟩
  have fU : u.readReg64 (.gpr 11) = flags := (regsU 11 (by decide)).trans fQ
  have start := hQ.append hU
  have boundU : (List.map (site base) [lostSite false, lostSite false + 1]).length = 2 := rfl
  by_cases nz : lost ≠ 0
  · refine ⟨_, u, start, by rw [List.length_append]; omega, ?_, frameU⟩
    have bLost : (lost != 0) = true := by
      change Bool.not (lost == 0#8) = true
      rw [show (lost == 0#8) = false from beq_eq_false_iff_ne.mpr nz]
      rfl
    have one : pending = true := by simp only [pending, hEligible, hReset, bLost,
      Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_or]
    rw [one]
    exact pcU.trans (by rw [if_neg nz]; rfl)
  have lost0 : lost = 0 := Classical.byContradiction nz
  have pending_rest : pending =
      (if sent = written then finish else decide (sent < written ∧
        sent < streamLimit ∧ connSent < connLimit)) := by
    have zero : (lost != 0) = false := by rw [lost0]; decide
    simp only [pending, hEligible, hReset, zero, Bool.not_false, Bool.false_or, Bool.true_and]
  have headU : u.pc = site base 38 := pcU.trans (by rw [if_pos lost0]; rfl)
  have loadU : Loaded base u.mem := memU.symm ▸ loadQ
  have slotU := frameU.2.2.2.2 10 (by decide) (by decide) (by decide)
  have readU (off : Word) (lease : s.mem.canRead (s.readReg64 (.gpr 10) + off) 8 = true) :
      u.mem.canRead (u.readReg64 (.gpr 10) + off) 8 = true := by rwa [memU, memQ, slotU]
  obtain ⟨v, hV, pcV, liveV, memV, spV, vecV, vSent, _, cmpV, regsV⟩ :=
    fetched_stream_sent base stop u false loadU liveU headU inside (readU 104 sentRead) (readU 96 writtenRead)
  rw [slotU, memU, memQ] at cmpV vSent
  have loadV : Loaded base v.mem := memV.symm ▸ loadU
  have fV : v.readReg64 (.gpr 11) = flags := (regsV 11 (by decide) (by decide)).trans fU
  have frameV : StreamFrame s v := frameU.trans
    ⟨liveV.trans liveU.symm, memV, spV, vecV, fun r _ n12 n13 => regsV r n12 n13⟩
  have boundV : (List.map (site base) [sentSite false, sentSite false + 1, sentSite false + 2]).length = 3 := rfl
  obtain ⟨w, hW, pcW, liveW, memW, spW, regsW, vecW⟩ :=
    fetched_strict_sent base stop v sent written loadV liveV pcV inside cmpV
  have frameW : StreamFrame s w := frameV.trans
    ⟨liveW.trans liveV.symm, memW, spW, vecW, by intro r _ _ _; simp [State.readReg64, regsW]⟩
  have boundW : (List.map (site base) (41 :: if sent = written then [] else [42])).length ≤ 2 := by
    simp only [List.length_map, List.length_cons]
    split <;> decide
  have loadW : Loaded base w.mem := memW.symm ▸ loadV
  have fW : w.readReg64 (.gpr 11) = flags := by simp [State.readReg64, regsW, ← fV]
  have wSent : w.readReg64 (.gpr 12) = sent := by
    change w.regs.read 12#5 = sent
    rw [regsW]
    exact vSent
  have comparisons := start.append (hV.append hW)
  by_cases eq : sent = written
  · have headW : w.pc = site base 51 := pcW.trans (by rw [if_pos eq])
    obtain ⟨k, hK, pcK, liveK, memK, spK, regsK, vecK⟩ :=
      fetched_strict_lost_fin base stop w loadW liveW headW inside
    rw [fW] at hK pcK
    have frameK : StreamFrame s k := frameW.trans
      ⟨liveK.trans liveW.symm, memK, spK, vecK, by intro r _ _ _; simp [State.readReg64, regsK]⟩
    have boundK : (List.map (site base) (51 :: if flags.getLsbD 7 then [] else [52])).length ≤ 2 := by
      simp only [List.length_map, List.length_cons]
      split <;> decide
    have tails := comparisons.append hK
    rw [pending_rest, if_pos eq]
    by_cases h : flags.getLsbD 7 = true
    · refine ⟨_, k, tails, by simp only [List.length_append]; omega, ?_, frameK⟩
      simpa only [finish, h, Bool.true_or, if_true] using pcK
    have h0 : flags.getLsbD 7 = false := Bool.eq_false_iff.mpr h
    have headK : k.pc = site base 62 := pcK.trans (by rw [h0]; rfl)
    have loadK : Loaded base k.mem := memK.symm ▸ loadW
    have fK : k.readReg64 (.gpr 11) = flags := by simp [State.readReg64, regsK, ← fW]
    obtain ⟨t, hT, pcT, liveT, memT, spT, vecT, regsT⟩ :=
      fetched_fin base stop k loadK liveK headK inside
    rw [fK] at pcT
    have boundT : (List.map (site base) [62, 63, 64]).length = 3 := rfl
    refine ⟨_, t, tails.append hT, by simp only [List.length_append]; omega, ?_,
      frameK.trans ⟨liveT.trans liveK.symm, memT, spT, vecT, fun r n11 _ _ => regsT r n11⟩⟩
    simpa only [finish, h, Bool.false_or] using pcT
  rw [pending_rest, if_neg eq]
  by_cases over : written < sent
  · have noMore : ¬ sent < written := by simp only [BitVec.lt_def] at *; omega
    refine ⟨_, w, comparisons, by simp only [List.length_append]; omega, ?_, frameW⟩
    simpa [eq, over, noMore] using pcW
  have headW : w.pc = site base 43 := by simpa only [eq, over, if_false] using pcW
  have slotW := frameW.2.2.2.2 10 (by decide) (by decide) (by decide)
  have connW : w.readReg64 .x1 = s.readReg64 .x1 := frameW.2.2.2.2 1 (by decide) (by decide) (by decide)
  have memoryW := frameW.2.1
  have leaseLimit : w.mem.canRead (w.readReg64 (.gpr 10) + 120) 8 = true := by
    rwa [memoryW, slotW]
  have leaseSent : w.mem.canRead (w.readReg64 .x1 + 2120) 8 = true := by
    rwa [memoryW, connW]
  have leaseConn : w.mem.canRead (w.readReg64 .x1 + 2112) 8 = true := by
    rwa [memoryW, connW]
  obtain ⟨t, hT, pcT, liveT, memT, spT, vecT, regsT⟩ :=
    fetched_strict_credit base stop w loadW liveW headW inside leaseLimit leaseSent leaseConn
  rw [wSent, memoryW, connW, slotW] at hT pcT
  change Path base stop (([43, 44, 45] ++ if sent < streamLimit then [46, 47, 48, 49] ++
    (if connSent < connLimit then [] else [50]) else []).map (site base)) w t at hT
  have boundT : (List.map (site base) ([43, 44, 45] ++ if sent < streamLimit then [46, 47, 48, 49] ++
      (if connSent < connLimit then [] else [50]) else [])).length ≤ 8 := by
    simp only [List.length_map, List.length_append]
    split
    · simp only [List.length_append]
      split <;> decide
    · decide
  have more : sent < written := by
    simp only [BitVec.lt_def] at *
    have unequal : sent.toNat ≠ written.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    omega
  refine ⟨_, t, comparisons.append hT, by simp only [List.length_append]; omega, ?_,
    frameW.trans ⟨liveT.trans liveW.symm, memT, spT, vecT, fun r _ n12 n13 => regsT r n12 n13⟩⟩
  simpa [more] using pcT

end Quic.AppPending.ARM64
