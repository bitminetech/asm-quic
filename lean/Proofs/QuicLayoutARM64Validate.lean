import Proofs.QuicLayoutARM64Short

namespace Quic.Layout.ARM64

open Arm64 Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private theorem compareZero (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_zero, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

private theorem eval_ne (base : Address) (s : State) (off : Address) :
    (program base).evalInst (.bCond .NE off) s =
      if s.pstate.z then s.advancePC else s.setPC (s.pc + off) := by
  cases c : s.pstate.z <;> simp [Program.evalInst, execInstWithSvc, ConditionHolds, c]

private def body (s : State) (addr : Address) (d : BitVec 5) (threshold : BitVec 12) :=
  let word := s.mem.read64 addr
  let load := (s.writeReg64 (.gpr d) word).advancePC
  let compare := load.setPState (AddWithCarry64 word (~~~threshold.zeroExtend 64) true).2
  compare.advancePC

private theorem loadedWord (s : State) (d : BitVec 5) (v : Address) (hd : d ≠ 31#5) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr d) = v := by
  simp [State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.write,
    RegFile.read, hd]

/-- A load and an immediate comparison leave the compared word and flags in
architectural state. The fetch proof uses the linked words for both instructions. -/
private theorem readCompare {base : Address} {s : State} (index : Nat)
    (hi : index + 1 < words.length)
    (b d : BitVec 5) (hd : d ≠ 31#5) (off : Address) (threshold : BitVec 12)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index))
    (readable : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true)
    (ldrWord : decode (words[index]'(by omega)) =
      some (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)))
    (cmpWord : decode words[index + 1] = some (.addSubImm .W64 .SUBS .xzr (.gpr d) threshold false)) :
    ∃ trace, BeforeReturn (program base) s trace
      (body s (s.readReg64 (.gpr b) + off) d threshold) ∧ trace.length = 2 := by
  let addr := s.readReg64 (.gpr b) + off
  let v := s.mem.read64 addr
  let t := (s.writeReg64 (.gpr d) v).advancePC
  have first : BeforeReturn (program base) s [observe s
      (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off))] t :=
    BeforeReturn.atWord ⟨index, by omega⟩ code running pc ldrWord
      (by intro r h; cases h) (eval_load base s b d off readable)
  have mem : t.mem = s.mem := rfl
  have live : t.status = .Running := running
  have tpc : t.pc = base + BitVec.ofNat 64 (4 * (index + 1)) := by
    simp [t, State.advancePC, State.setPC, State.writeReg64, pc, Nat.mul_add, BitVec.ofNat_add,
      BitVec.add_assoc]
  have second : BeforeReturn (program base) t [observe t
      (.addSubImm .W64 .SUBS .xzr (.gpr d) threshold false)]
      (body s addr d threshold) := by
    apply BeforeReturn.atWord ⟨index + 1, hi⟩ (by rw [mem]; exact code) live tpc cmpWord
    · intro r h
      cases h
    · rw [eval_cmp, loadedWord s d v hd]
      rfl
  exact ⟨_, first.join second, rfl⟩

private def Test.condition : Bool → CondCode
  | true => .CC
  | false => .NE

private def Test.pass (atLeast : Bool) (actual threshold : Address) : Bool :=
  if atLeast then decide (threshold.toNat ≤ actual.toNat) else actual == threshold

private theorem advanceThree (s : State) (addr : Address) (d : BitVec 5) (v : BitVec 12) :
    (body s addr d v).advancePC.pc = s.pc + 12 := by
  simp [body, State.advancePC, State.setPC, State.setPState, State.writeReg64,
    BitVec.add_assoc, BitVec.reduceAdd]

private theorem bodyPosition (s : State) (addr : Address) (d : BitVec 5) (v : BitVec 12) :
    (body s addr d v).pc = s.pc + 8 := by
  simp [body, State.advancePC, State.setPC, State.setPState, State.writeReg64,
    BitVec.add_assoc, BitVec.reduceAdd]

private def taken (s : State) (atLeast : Bool) (b d : BitVec 5) (off : Address)
    (threshold : BitVec 12) (jump : Address) :=
  let addr := s.readReg64 (.gpr b) + off
  let state := body s addr d threshold
  if Test.pass atLeast (s.mem.read64 addr) (threshold.zeroExtend 64)
  then state.advancePC else state.setPC (state.pc + jump)

/-- A linked load, immediate comparison and conditional branch implements
the unsigned lower bound or equality check at that site. -/
private theorem readGuard {base : Address} {s : State} (index : Nat)
    (hi : index + 2 < words.length)
    (b d : BitVec 5) (hd : d ≠ 31#5) (off : Address) (threshold : BitVec 12)
    (jump : Address) (atLeast : Bool)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index))
    (readable : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true)
    (ldrWord : decode (words[index]'(by omega)) =
      some (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)))
    (cmpWord : decode (words[index + 1]'(by omega)) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr d) threshold false))
    (branchWord : decode words[index + 2] = some (.bCond (Test.condition atLeast) jump)) :
    ∃ trace, BeforeReturn (program base) s trace (taken s atLeast b d off threshold jump) ∧
      trace.length = 3 := by
  obtain ⟨trace, first, length⟩ := readCompare index (by omega) b d hd off threshold
    code running pc readable ldrWord cmpWord
  let addr := s.readReg64 (.gpr b) + off
  let t := body s addr d threshold
  have tpc : t.pc = base + BitVec.ofNat 64 (4 * (index + 2)) := by
    rw [bodyPosition, pc, BitVec.add_assoc]
    simp [Nat.mul_add, BitVec.ofNat_add]
  have second : BeforeReturn (program base) t [observe t (.bCond (Test.condition atLeast) jump)]
      (taken s atLeast b d off threshold jump) := by
    apply BeforeReturn.atWord ⟨index + 2, hi⟩ (by exact code) (by exact running) tpc branchWord
    · intro r h
      cases h
    · cases atLeast
      · change (program base).evalInst (.bCond .NE jump) t = _
        rw [eval_ne]
        have eq : t.pstate.z = (s.mem.read64 addr == threshold.zeroExtend 64) :=
          compareZero _ _
        rw [eq]
        rfl
      · change (program base).evalInst (.bCond .CC jump) t = _
        rw [eval_cc]
        have eq : t.pstate.c = decide ((threshold.zeroExtend 64).toNat ≤ (s.mem.read64 addr).toNat) :=
          compareCarry _ _
        rw [eq]
        rfl
  exact ⟨_, first.join second, by simp [length]⟩

private theorem takenMem (s : State) (test : Bool) (b d : BitVec 5) (off : Address)
    (v : BitVec 12) (jump : Address) :
    (taken s test b d off v jump).mem = s.mem := by
  dsimp only [taken]
  split <;> rfl

private theorem takenStatus (s : State) (test : Bool) (b d : BitVec 5) (off : Address)
    (v : BitVec 12) (jump : Address) :
    (taken s test b d off v jump).status = s.status := by
  dsimp only [taken]
  split <;> rfl

private theorem takenReg (s : State) (test : Bool) (b d : BitVec 5) (off : Address)
    (v : BitVec 12) (jump : Address) (r : BitVec 5) (h : r ≠ d) :
    (taken s test b d off v jump).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  dsimp only [taken]
  split <;>
    simp [body, State.advancePC, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, h] <;> split <;> first | rfl | (split <;> simp [h])

private theorem takenPC (s : State) (test : Bool) (b d : BitVec 5) (off : Address)
    (v : BitVec 12) (jump : Address) :
    (taken s test b d off v jump).pc = s.pc +
      if Test.pass test (s.mem.read64 (s.readReg64 (.gpr b) + off)) (v.zeroExtend 64)
      then 12 else 8 + jump := by
  dsimp only [taken]
  split <;> rename_i h
  · rw [advanceThree]
  · simp only [State.setPC, bodyPosition, BitVec.add_assoc, h, if_false, if_neg]

/-- When both physical extents suffice, execution reaches the first config load. -/
theorem beginValidation {os : OS} {load : Load os.profile} {s : State}
    (entry : Entry os load s)
    (outputRoom : resultSize ≤ (key os load s).outputExtent)
    (configRoom : configPrefix ≤ (key os load s).configExtent) :
    ∃ trace t, BeforeReturn (program load.actualEntry) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.pc = load.actualEntry + 24 ∧ trace.length = 6 := by
  let base := load.actualEntry
  have outGuard : Test.pass true (s.mem.read64 (extentPtr s + 8)) 32 = true := by
    simp only [key, publicView, resultSize, readWord_at] at outputRoom
    exact decide_eq_true outputRoom
  have confGuard : Test.pass true (s.mem.read64 (extentPtr s + 0)) 192 = true := by
    simp only [key, publicView, configPrefix, readWord_at] at configRoom
    exact decide_eq_true configRoom
  change Test.pass true (s.mem.read64 (s.readReg64 (.gpr 1) + 8)) ((32 : BitVec 12).zeroExtend 64) = true at outGuard
  change Test.pass true (s.mem.read64 (s.readReg64 (.gpr 1) + 0)) ((192 : BitVec 12).zeroExtend 64) = true at confGuard
  let s1 := taken s true 1 9 8 32 368
  have read1 : s.mem.canRead (s.readReg64 (.gpr 1) + 8) 8 = true := by
    simpa [extentPtr, configPtr] using entry.extentReadable 8 (by decide)
  obtain ⟨tr1, path1, len1⟩ := readGuard (base := base) (s := s) 0 (by decide)
    1 9 (by decide) 8 32 368 true
    entry.code entry.running (by simpa [base] using entry.pc) read1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have raw1 := takenPC s true 1 9 8 32 368
  have pc1 : s1.pc = base + 12 := by
    simpa only [s1, entry.pc, base, extentPtr, outGuard, if_true, BitVec.add_assoc, BitVec.reduceAdd] using raw1
  let s2 := taken s1 true 1 9 0 192 364
  have mem1 : s1.mem = s.mem := by simp only [s1, takenMem]
  have live1 : s1.status = .Running := by simpa only [s1, takenStatus] using entry.running
  have read2 : s1.mem.canRead (s1.readReg64 (.gpr 1) + 0) 8 = true := by
    simpa [extentPtr, configPtr, s1, takenMem, takenReg] using entry.extentReadable 0 (by decide)
  obtain ⟨tr2, path2, len2⟩ := readGuard (base := base) (s := s1) 3 (by decide)
    1 9 (by decide) 0 192 364 true
    (by rw [mem1]; exact entry.code) live1 pc1 read2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r1 : s1.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) :=
    takenReg s true 1 9 8 32 368 1 (by decide)
  have raw2 := takenPC s1 true 1 9 0 192 364
  rw [mem1, r1] at raw2
  have pc2 : s2.pc = base + 24 := by
    simpa only [s2, s1, takenMem, takenReg, reduceCtorEq, BitVec.reduceEq, decide_not, of_decide_eq_false, pc1, base, extentPtr, confGuard, if_true, BitVec.add_assoc, BitVec.reduceAdd] using raw2
  refine ⟨_, s2, path1.join path2, ?_, ?_, ?_, ?_, pc2, ?_⟩
  · exact takenMem s1 true 1 9 0 192 364 |>.trans mem1
  · exact takenStatus s1 true 1 9 0 192 364 |>.trans live1
  · exact (takenReg s1 true 1 9 0 192 364 0 (by decide)).trans
      (takenReg s true 1 9 8 32 368 0 (by decide))
  · exact (takenReg s1 true 1 9 0 192 364 2 (by decide)).trans
      (takenReg s true 1 9 8 32 368 2 (by decide))
  · simp [len1, len2]

private theorem natEQ (v : Address) : (v == 1#64) = decide (v.toNat = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.toNat_inj.symm

set_option maxHeartbeats 2000000 in
/-- The linked advertised-size and version checks reject either malformed
header and continue to the key-type check only after both comparisons pass. -/
theorem headerWords {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 24)
    (readSize : s.mem.canRead (configPtr s + 0) 8 = true)
    (readVersion : s.mem.canRead (configPtr s + 8) 8 = true) :
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.pc = base +
        (if configPrefix ≤ readWord (byteAt s (configPtr s)) 0 ∧
              readWord (byteAt s (configPtr s)) 8 = 1 then 48 else 384) ∧
      trace.length ≤ 6 := by
  let a := taken s true 0 9 0 192 352
  obtain ⟨first, startPath, firstLen⟩ := readGuard (base := base) (s := s) 6 (by decide)
    0 9 (by decide) 0 192 352 true code running pc readSize
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have aMem : a.mem = s.mem := takenMem s true 0 9 0 192 352
  have aRunning : a.status = .Running :=
    (takenStatus s true 0 9 0 192 352).trans running
  have aConfig : configPtr a = configPtr s := takenReg s true 0 9 0 192 352 0 (by decide)
  have aOutput : outputPtr a = outputPtr s := takenReg s true 0 9 0 192 352 2 (by decide)
  let advertised := readWord (byteAt s (configPtr s)) 0
  let version := readWord (byteAt s (configPtr s)) 8
  have advertisedWord : advertised = (s.mem.read64 (configPtr s + BitVec.ofNat 64 0)).toNat :=
    readWord_at s (configPtr s) 0
  have versionWord : version = (s.mem.read64 (configPtr s + BitVec.ofNat 64 8)).toNat :=
    readWord_at s (configPtr s) 8
  have passSize : Test.pass true (s.mem.read64 (configPtr s + 0)) ((192 : BitVec 12).zeroExtend 64) =
      decide (configPrefix ≤ advertised) := by
    rw [advertisedWord]
    rfl
  have passVersion : Test.pass false (s.mem.read64 (configPtr s + 8)) ((1 : BitVec 12).zeroExtend 64) =
      decide (version = 1) :=
    (natEQ (s.mem.read64 (configPtr s + 8))).trans
      (congrArg (fun n : Nat => decide (n = 1)) versionWord.symm)
  have aPC : a.pc = base + (if configPrefix ≤ advertised then 36 else 384) := by
    change (taken s true 0 9 0 192 352).pc = _
    rw [takenPC, pc, ← configPtr, passSize]
    by_cases size : configPrefix ≤ advertised <;>
      simp only [size, decide_true, decide_false, Bool.false_eq_true, if_true, if_false, if_neg, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl
  by_cases size : configPrefix ≤ advertised
  · let b := taken a false 0 9 8 1 340
    have live : a.pc = base + 36 := by simpa only [size, if_true] using aPC
    have readable : a.mem.canRead (a.readReg64 (.gpr 0) + 8) 8 = true := by
      change a.mem.canRead (configPtr a + 8) 8 = true
      simpa only [aMem, aConfig] using readVersion
    obtain ⟨second, finish, secondLen⟩ := readGuard (base := base) (s := a) 9 (by decide)
      0 9 (by decide) 8 1 340 false (by rw [aMem]; exact code)
      aRunning live readable (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have bPC : b.pc = base + (if version = 1 then 48 else 384) := by
      change (taken a false 0 9 8 1 340).pc = _
      rw [takenPC, live, aMem, ← configPtr, aConfig, passVersion]
      by_cases v : version = 1 <;> simp only [v, decide_true, decide_false, Bool.false_eq_true, if_true, if_false, if_neg, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl
    refine ⟨_, b, startPath.join finish, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (takenMem a false 0 9 8 1 340).trans aMem
    · exact (takenStatus a false 0 9 8 1 340).trans aRunning
    · exact (takenReg a false 0 9 8 1 340 0 (by decide)).trans aConfig
    · exact (takenReg a false 0 9 8 1 340 2 (by decide)).trans aOutput
    · have cond : (configPrefix ≤ advertised ∧ version = 1) ↔ version = 1 :=
        ⟨And.right, fun v => ⟨size, v⟩⟩
      change b.pc = base + (if configPrefix ≤ advertised ∧ version = 1 then 48 else 384)
      simp only [cond]
      exact bPC
    · simp [firstLen, secondLen]
  · refine ⟨first, a, startPath, aMem, aRunning, aConfig, aOutput, ?_, ?_⟩
    · change a.pc = base + (if configPrefix ≤ advertised ∧ version = 1 then 48 else 384)
      rw [if_neg (fun both => size both.1)]
      rw [if_neg size] at aPC
      exact aPC
    · simpa only [firstLen] using (by decide : 3 ≤ 6)

/-- The malformed branch executes the native status write and caller return. -/
theorem invalidSuffix {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 384) :
    ∃ trace t, Fetched (program base) s trace t ∧ trace.length = 2 ∧
      t.mem = s.mem ∧ t.pc = s.readReg64 (.gpr 30) ∧ configPtr t = 6 := by
  let u := (s.writeReg64 (.gpr 0) 6).advancePC
  let t := u.setPC (u.readReg64 (.gpr 30))
  have first : BeforeReturn (program base) s
      [observe s (.moveWide .W64 .MOVZ (.gpr 0) 6 0)] u := by
    apply BeforeReturn.atWord ⟨96, by decide⟩ code running pc (by decide +kernel)
    · intro r h
      cases h
    · rfl
  have upc : u.pc = base + 388 := by
    simp [u, State.advancePC, State.setPC, State.writeReg64, pc, BitVec.add_assoc, BitVec.reduceAdd]
  have tail : Fetched (program base) u [observe u (.ret (.gpr 30))] t := by
    have fetch := fetchAt (memory := u.mem) (by exact code) ⟨97, by decide⟩
    change (program base).fetchMem u.mem (base + 388) = decode words[97] at fetch
    rw [← upc, show decode words[97] = some (.ret (.gpr 30)) by decide +kernel] at fetch
    exact Fetched.ret running fetch
  refine ⟨_, t, first.thenReturn tail, rfl, rfl, ?_, rfl⟩
  simp [t, u, State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

private theorem eval_eq (base : Address) (s : State) (off : Address) :
    (program base).evalInst (.bCond .EQ off) s =
      if s.pstate.z then s.setPC (s.pc + off) else s.advancePC := by
  cases c : s.pstate.z <;> simp [Program.evalInst, execInstWithSvc, ConditionHolds, c]

private theorem bodyReg (s : State) (addr : Address) (d r : BitVec 5)
    (v : BitVec 12) (ne : r ≠ d) :
    (body s addr d v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases h : d = 31#5 <;> simp [body, State.advancePC, State.setPC,
    State.setPState, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h, ne]

private theorem equalWord (v : Address) (n : Nat) (bounded : n < 2^64) :
    (v == BitVec.ofNat 64 n) = decide (v.toNat = n) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt bounded]

/-- The two supported key types reach the first count load. Any other key
type takes the malformed branch. -/
theorem keyTypeCheck {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 48)
    (readKey : s.mem.canRead (configPtr s + 16) 8 = true) :
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.pc = base + (if readWord (byteAt s (configPtr s)) 16 = 1 ∨
        readWord (byteAt s (configPtr s)) 16 = 2 then 68 else 384) ∧ trace.length ≤ 5 := by
  let addr := configPtr s + 16
  let value := s.mem.read64 addr
  let a := body s addr 9 1
  obtain ⟨first, firstPath, firstLen⟩ := readCompare (base := base) (s := s) 12 (by decide)
    0 9 (by decide) 16 1 code running pc readKey (by decide +kernel) (by decide +kernel)
  have aPC : a.pc = base + 56 := by
    change (body s addr 9 1).pc = _
    rw [bodyPosition, pc, BitVec.add_assoc]
    rfl
  have az : a.pstate.z = (value == 1#64) := compareZero _ _
  have aConfig : configPtr a = configPtr s := bodyReg s addr 9 0 1 (by decide)
  have aOutput : outputPtr a = outputPtr s := bodyReg s addr 9 2 1 (by decide)
  have readValue : readWord (byteAt s (configPtr s)) 16 = value.toNat :=
    readWord_at s (configPtr s) 16
  by_cases isOne : value.toNat = 1
  · let t := a.setPC (a.pc + 12)
    have path : BeforeReturn (program base) a [observe a (.bCond .EQ 12)] t := by
      apply BeforeReturn.atWord ⟨14, by decide⟩ (by exact code) (by exact running) aPC (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_eq, az, equalWord value 1 (by decide), decide_eq_true isOne]
        rfl
    refine ⟨_, t, firstPath.join path, rfl, running, aConfig, aOutput, ?_, ?_⟩
    · change (a.pc + 12) = _
      rw [aPC, readValue, if_pos (Or.inl isOne), BitVec.add_assoc]
      rfl
    · simp [firstLen]
  · let b := a.advancePC
    have path : BeforeReturn (program base) a [observe a (.bCond .EQ 12)] b := by
      apply BeforeReturn.atWord ⟨14, by decide⟩ (by exact code) (by exact running) aPC (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_eq, az, equalWord value 1 (by decide), decide_eq_false isOne]
        rfl
    have bPC : b.pc = base + 60 := by
      change a.pc + 4 = _
      rw [aPC, BitVec.add_assoc]
      rfl
    have bv : b.readReg64 (.gpr 9) = value := loadedWord s 9 value (by decide)
    let c := (b.setPState (AddWithCarry64 value (~~~2#64) true).2).advancePC
    have cPath : BeforeReturn (program base) b
        [observe b (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false)] c := by
      apply BeforeReturn.atWord ⟨15, by decide⟩ (by exact code) (by exact running) bPC (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_cmp, bv]
        rfl
    have cPC : c.pc = base + 64 := by
      change b.pc + 4 = _
      rw [bPC, BitVec.add_assoc]
      rfl
    have cz : c.pstate.z = decide (value.toNat = 2) :=
      (compareZero _ _).trans (equalWord value 2 (by decide))
    let t := if value.toNat = 2 then c.advancePC else c.setPC (c.pc + 320)
    have finalPath : BeforeReturn (program base) c [observe c (.bCond .NE 320)] t := by
      apply BeforeReturn.atWord ⟨16, by decide⟩ (by exact code) (by exact running) cPC (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_ne, cz]
        by_cases isTwo : value.toNat = 2
        · simp only [t, isTwo, if_true, decide_true]
        · simp only [t, isTwo, if_false, decide_false, Bool.false_eq_true]
    refine ⟨_, t, firstPath.join (path.join (cPath.join finalPath)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [t]
      split <;> rfl
    · dsimp only [t]
      split <;> exact running
    · dsimp only [t]
      split <;> exact aConfig
    · dsimp only [t]
      split <;> exact aOutput
    · rw [readValue]
      have supported : (value.toNat = 1 ∨ value.toNat = 2) ↔ value.toNat = 2 :=
        ⟨fun h => h.resolve_left isOne, Or.inr⟩
      simp only [supported, t]
      split
      · change c.pc + 4 = _
        rw [cPC, BitVec.add_assoc]
        rfl
      · change c.pc + 320 = _
        rw [cPC, BitVec.add_assoc]
        rfl
    · simp [firstLen]

private theorem eval_zeroBranch (base : Address) (s : State) (r : BitVec 5) (off : Address) :
    (program base).evalInst (.cbz .W64 false (.gpr r) off) s =
      if s.readReg64 (.gpr r) = 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg]

private theorem eval_cmpReg (base : Address) (s : State) (d r : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr d) (.gpr r) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr d)) (~~~s.readReg64 (.gpr r)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, shiftVal, shift64]

private theorem eval_upperBranch (base : Address) (s : State) (inclusive : Bool) (jump : Address) :
    (program base).evalInst (.bCond (if inclusive then .HI else .CS) jump) s =
      if s.pstate.c && (!inclusive || !s.pstate.z)
      then s.setPC (s.pc + jump) else s.advancePC := by
  cases inclusive <;> cases c : s.pstate.c <;> cases z : s.pstate.z <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, c, z]

private theorem upperFlags (x y : Address) (inclusive : Bool) :
    ((AddWithCarry64 x (~~~y) true).2.c && (!inclusive || !(AddWithCarry64 x (~~~y) true).2.z)) =
      decide (if inclusive then y.toNat < x.toNat else y.toNat ≤ x.toNat) := by
  rw [compareCarry, compareZero]
  cases inclusive
  · simp
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, if_true]
    constructor
    · rintro ⟨le, ne⟩
      exact Nat.lt_of_le_of_ne le (fun eq => ne (BitVec.eq_of_toNat_eq eq.symm))
    · intro lt
      exact ⟨Nat.le_of_lt lt, fun eq => Nat.ne_of_lt lt (congrArg BitVec.toNat eq.symm)⟩

private theorem regAdvance (s : State) (r : Reg) : s.advancePC.readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem regWriteOther (s : State) (d r : BitVec 5) (v : Address) (h : r ≠ d) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases hd : d = 31#5 <;> simp [State.advancePC, State.setPC,
    State.writeReg64, State.readReg64, RegFile.write, RegFile.read, hd, h]

private theorem eqZero (x : Address) : x = 0 ↔ x.toNat = 0 :=
  BitVec.toNat_inj.symm

private theorem offsetNext (base : Address) (s : State) (i : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    s.advancePC.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  simp [State.advancePC, State.setPC, pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetJump (base : Address) (s : State) (i k : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    (s.setPC (s.pc + BitVec.ofNat 64 k)).pc = base + BitVec.ofNat 64 (4 * i + k) := by
  simp [State.setPC, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem movZero (base : Address) (s : State) (d : BitVec 5) (n : BitVec 16) (k : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr d) n k) s =
      (s.writeReg64 (.gpr d) (n.zeroExtend 64 <<< k)).advancePC := rfl

private def withinCount (limit : Address) (inclusive : Bool) (value : Address) : Prop :=
  0 < value.toNat ∧
  if inclusive then value.toNat ≤ limit.toNat else value.toNat < limit.toNat

private instance (limit v : Address) (inclusive : Bool) : Decidable (withinCount limit inclusive v) := by
  unfold withinCount
  infer_instance

/-- The linked count load uses a zero check followed by an unsigned upper
bound, preserving the loaded value in the count register. -/
private theorem countCheck {base : Address} {s : State} (i off : Nat)
    (indexed : i + 4 < words.length) (zJump upperJump : Nat)
    (zeroTarget : 4 * (i + 1) + zJump = 384) (upperTarget : 4 * (i + 4) + upperJump = 384)
    (d upper : BitVec 5) (dNonzero : d ≠ 31#5) (upperNonzero : upper ≠ 31#5)
    (neq : d ≠ upper) (dNotConfig : (0#5) ≠ d) (upperNotConfig : (0#5) ≠ upper)
    (dNotOut : (2#5) ≠ d) (upperNotOut : (2#5) ≠ upper)
    (n : BitVec 16) (shift : Nat) (inclusive : Bool)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (readable : s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true)
    (d0 : decode (words[i]'(by omega)) = some (.ldr .W64 .X64 false (.gpr d)
      (.Offset (.gpr 0) (BitVec.ofNat 64 off))))
    (d1 : decode (words[i + 1]'(by omega)) = some (.cbz .W64 false (.gpr d) (BitVec.ofNat 64 zJump)))
    (d2 : decode (words[i + 2]'(by omega)) = some (.moveWide .W64 .MOVZ (.gpr upper) n shift))
    (d3 : decode (words[i + 3]'(by omega)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr d) (.gpr upper) .LSL 0))
    (d4 : decode words[i + 4] = some (.bCond (if inclusive then .HI else .CS) (BitVec.ofNat 64 upperJump))) :
    let value := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
    let limit := n.zeroExtend 64 <<< shift
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr d) = value ∧ t.pc = base +
        (if withinCount limit inclusive value then BitVec.ofNat 64 (4 * (i + 5)) else 384) ∧
      trace.length ≤ 5 := by
  let value := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
  let limit := n.zeroExtend 64 <<< shift
  let a := (s.writeReg64 (.gpr d) value).advancePC
  have path1 : BeforeReturn (program base) s
      [observe s (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr 0) (BitVec.ofNat 64 off)))] a :=
    BeforeReturn.atWord ⟨i, by omega⟩ code running pc d0
      (fun _ h => by cases h) (eval_load base s 0 d _ readable)
  have aPC : a.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := offsetNext base _ i pc
  have aReg : a.readReg64 (.gpr d) = value := loadedWord s d value dNonzero
  have aConfig : configPtr a = configPtr s := regWriteOther s d 0 value dNotConfig
  have aOut : outputPtr a = outputPtr s := regWriteOther s d 2 value dNotOut
  by_cases zero : value = 0
  · let t := a.setPC (a.pc + BitVec.ofNat 64 zJump)
    have path2 : BeforeReturn (program base) a
        [observe a (.cbz .W64 false (.gpr d) (BitVec.ofNat 64 zJump))] t := by
      apply BeforeReturn.atWord ⟨i + 1, by omega⟩ (by exact code) (by exact running) aPC d1
      · intro r h
        cases h
      · rw [eval_zeroBranch, aReg, if_pos zero]
    refine ⟨_, t, path1.join path2, rfl, running, aConfig, aOut, aReg, ?_, (by decide : 2 ≤ 5)⟩
    have invalid : ¬withinCount limit inclusive value := by simp [withinCount, zero]
    rw [if_neg invalid]
    exact (offsetJump base a (i + 1) zJump aPC).trans (by rw [zeroTarget]; rfl)
  · let b := a.advancePC
    have path2 : BeforeReturn (program base) a
        [observe a (.cbz .W64 false (.gpr d) (BitVec.ofNat 64 zJump))] b := by
      apply BeforeReturn.atWord ⟨i + 1, by omega⟩ (by exact code) (by exact running) aPC d1
      · intro r h
        cases h
      · rw [eval_zeroBranch, aReg, if_neg zero]
    have bPC : b.pc = base + BitVec.ofNat 64 (4 * (i + 2)) := offsetNext base a (i + 1) aPC
    let c := (b.writeReg64 (.gpr upper) limit).advancePC
    have path3 : BeforeReturn (program base) b
        [observe b (.moveWide .W64 .MOVZ (.gpr upper) n shift)] c :=
      BeforeReturn.atWord ⟨i + 2, by omega⟩ (by exact code) (by exact running) bPC d2
        (fun _ h => by cases h) (movZero base b upper n shift)
    have cPC : c.pc = base + BitVec.ofNat 64 (4 * (i + 3)) := offsetNext base _ (i + 2) bPC
    have cVal : c.readReg64 (.gpr d) = value := (regWriteOther b upper d limit neq).trans aReg
    have cLimit : c.readReg64 (.gpr upper) = limit := loadedWord b upper limit upperNonzero
    have cConfig : configPtr c = configPtr s := (regWriteOther b upper 0 limit upperNotConfig).trans aConfig
    have cOut : outputPtr c = outputPtr s := (regWriteOther b upper 2 limit upperNotOut).trans aOut
    let e := (c.setPState (AddWithCarry64 value (~~~limit) true).2).advancePC
    have path4 : BeforeReturn (program base) c
        [observe c (.addSubShift .W64 .SUBS .xzr (.gpr d) (.gpr upper) .LSL 0)] e := by
      apply BeforeReturn.atWord ⟨i + 3, by omega⟩ (by exact code) (by exact running) cPC d3
      · intro r h
        cases h
      · rw [eval_cmpReg, cVal, cLimit]
    have ePC : e.pc = base + BitVec.ofNat 64 (4 * (i + 4)) := offsetNext base _ (i + 3) cPC
    let bad := if inclusive then limit.toNat < value.toNat else limit.toNat ≤ value.toNat
    let t := if bad then e.setPC (e.pc + BitVec.ofNat 64 upperJump) else e.advancePC
    have cond : (e.pstate.c && (!inclusive || !e.pstate.z)) = decide bad := upperFlags _ _ _
    have path5 : BeforeReturn (program base) e
        [observe e (.bCond (if inclusive then .HI else .CS) (BitVec.ofNat 64 upperJump))] t := by
      apply BeforeReturn.atWord ⟨i + 4, indexed⟩ (by exact code) (by exact running) ePC d4
      · intro r h
        cases h
      · rw [eval_upperBranch, cond]
        simp only [t, decide_eq_true_eq]
    have positive : 0 < value.toNat := Nat.pos_of_ne_zero (fun h => zero ((eqZero value).mpr h))
    have good : withinCount limit inclusive value ↔ ¬bad := by
      cases inclusive <;> simp [withinCount, bad, positive, Nat.not_lt, Nat.not_le]
    refine ⟨_, t, path1.join (path2.join (path3.join (path4.join path5))), ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 5 ≤ 5)⟩
    · dsimp only [t]; split <;> rfl
    · dsimp only [t]; split <;> exact running
    · dsimp only [t]; split <;> exact cConfig
    · dsimp only [t]; split <;> exact cOut
    · dsimp only [t]; split <;> exact cVal
    · by_cases failed : bad
      · rw [if_neg (fun h => good.mp h failed)]
        have jump := offsetJump base e (i + 4) upperJump ePC
        rw [upperTarget] at jump
        simpa only [t, failed, if_true, if_false, not_true_eq_false] using jump
      · rw [if_pos (good.mpr failed)]
        simpa only [t, failed, if_false] using offsetNext base e (i + 4) ePC

/-- The linked connection count must be positive and within its configured limit. -/
theorem connectionCountCheck {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 68)
    (readable : s.mem.canRead (configPtr s + 56) 8 = true) :
    let count := s.mem.read64 (configPtr s + 56)
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr 9) = count ∧ t.pc = base +
        (if 0 < count.toNat ∧ count.toNat < 2^16 then 88 else 384) ∧
      trace.length ≤ 5 := by
  exact countCheck 17 56 (by decide) 312 300 (by decide) (by decide)
    9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    1 16 false code running pc readable
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The linked stream count must be positive and within its configured limit. -/
theorem streamCountCheck {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 88)
    (readable : s.mem.canRead (configPtr s + 64) 8 = true) :
    let count := s.mem.read64 (configPtr s + 64)
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr 10) = count ∧ t.pc = base +
        (if 0 < count.toNat ∧ count.toNat ≤ 2^20 then 108 else 384) ∧
      trace.length ≤ 5 := by
  exact countCheck 22 64 (by decide) 292 280 (by decide) (by decide)
    10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    16 16 true code running pc readable
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Quic.Layout.ARM64
