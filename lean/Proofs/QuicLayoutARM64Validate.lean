import Proofs.QuicLayoutARM64Short
import Proofs.QuicLayoutArithmetic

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
      trace.length ≤ 5 ∧
      (∀ r, r ≠ d → r ≠ upper → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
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
    refine ⟨_, t, path1.join path2, rfl, running, aConfig, aOut, aReg, ?_, (by decide : 2 ≤ 5), ?_⟩
    · have invalid : ¬withinCount limit inclusive value := by simp [withinCount, zero]
      rw [if_neg invalid]
      exact (offsetJump base a (i + 1) zJump aPC).trans (by rw [zeroTarget]; rfl)
    · intro r rd _
      exact regWriteOther s d r value rd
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
    refine ⟨_, t, path1.join (path2.join (path3.join (path4.join path5))), ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 5 ≤ 5), ?_⟩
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
    · intro r rd ru
      have same : c.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
        (regWriteOther b upper r limit ru).trans (regWriteOther s d r value rd)
      dsimp only [t]
      split <;> exact same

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
  obtain ⟨xs, t, path, mem, live, cfg, out, reg, pos, len, _⟩ := countCheck 17 56 (by decide) 312 300 (by decide) (by decide)
    9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    1 16 false code running pc readable
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨xs, t, path, mem, live, cfg, out, reg, pos, len⟩

/-- The linked stream count must be positive and within its configured limit. -/
theorem streamCountCheck {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 88)
    (readable : s.mem.canRead (configPtr s + 64) 8 = true) :
    let count := s.mem.read64 (configPtr s + 64)
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr 10) = count ∧ t.pc = base +
        (if 0 < count.toNat ∧ count.toNat ≤ 2^20 then 108 else 384) ∧
      trace.length ≤ 5 ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := by
  obtain ⟨xs, t, path, mem, live, cfg, out, reg, pos, len, keep⟩ := countCheck 22 64 (by decide) 292 280 (by decide) (by decide)
    10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    16 16 true code running pc readable
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨xs, t, path, mem, live, cfg, out, reg, pos, len, keep 9 (by decide) (by decide)⟩

private theorem subOne (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem regFlags (s : State) (f : PState) (r : Reg) :
    (s.setPState f).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem regPC (s : State) (p : Address) (r : Reg) :
    (s.setPC p).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem beforeAdvanceRegOther (s : State) (d r : BitVec 5) (v : Address) (h : r ≠ d) :
    (s.writeReg64 (.gpr d) v).readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
  (regAdvance (s.writeReg64 (.gpr d) v) (.gpr r)).symm.trans (regWriteOther s d r v h)

private theorem beforeAdvanceReg (s : State) (d : BitVec 5) (v : Address) (h : d ≠ 31#5) :
    (s.writeReg64 (.gpr d) v).readReg64 (.gpr d) = v :=
  (regAdvance (s.writeReg64 (.gpr d) v) (.gpr d)).symm.trans (loadedWord s d v h)

private def andFlags (x y : Address) : PState :=
  { n := (x &&& y).msb, z := (x &&& y) == 0#64, c := false, v := false }

private theorem eval_ands (base : Address) (s : State) (x y : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ANDS .xzr (.gpr x) (.gpr y) .LSL 0) s =
      (s.setPState (andFlags (s.readReg64 (.gpr x)) (s.readReg64 (.gpr y)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, andFlags, State.readReg,
    State.writeReg, State.writeReg64, shiftVal, shift64]

private theorem eval_shift40 (base : Address) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM (.gpr 12) (.gpr 12) 24 23) s =
      (s.writeReg64 (.gpr 12) (s.readReg64 (.gpr 12) <<< 40)).advancePC := by
  rfl

private def heapOK (word : Address) : Prop :=
  2^16 ≤ word.toNat ∧ word.toNat ≤ 2^40 ∧ word.toNat &&& (word.toNat - 1) = 0

private instance (w : Address) : Decidable (heapOK w) := by
  unfold heapOK
  infer_instance

/-- The linked heap check enforces both size bounds and the one-bit rule. -/
theorem heapCheck {base : Address} {s : State} (code : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 108)
    (readHeap : s.mem.canRead (configPtr s + 72) 8 = true) :
    let heap := s.mem.read64 (configPtr s + 72)
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧
      t.status = .Running ∧ configPtr t = configPtr s ∧ outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      t.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) ∧ t.readReg64 (.gpr 11) = heap ∧
      t.pc = base + (if heapOK heap then 152 else 384) ∧ trace.length ≤ 11 := by
  let heap := s.mem.read64 (configPtr s + 72)
  let q28 := (s.writeReg64 (.gpr 11) heap).advancePC
  have step27 : BeforeReturn (program base) s [observe s (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 0) 72))] q28 := by
    apply BeforeReturn.atWord ⟨27, by decide⟩ (by exact code) (by exact running) pc (by decide +kernel)
    · intro r h
      cases h
    · exact eval_load base s 0 11 72 readHeap
  have pc28 : q28.pc = base + 112 := offsetNext base _ 27 pc
  let q29 := (q28.writeReg64 (.gpr 12) 65536#64).advancePC
  have step28 : BeforeReturn (program base) q28 [observe q28 (.moveWide .W64 .MOVZ (.gpr 12) 1 16)] q29 := by
    apply BeforeReturn.atWord ⟨28, by decide⟩ (by exact code) (by exact running) pc28 (by decide +kernel)
    · intro r h
      cases h
    · rfl
  have pc29 : q29.pc = base + 116 := offsetNext base _ 28 pc28
  let q30 := (q29.setPState (AddWithCarry64 heap (~~~65536#64) true).2).advancePC
  have step29 : BeforeReturn (program base) q29 [observe q29 (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0)] q30 := by
    apply BeforeReturn.atWord ⟨29, by decide⟩ (by exact code) (by exact running) pc29 (by decide +kernel)
    · intro r h
      cases h
    · rw [eval_cmpReg, loadedWord _ 12 _ (by decide), regWriteOther _ 12 11 _ (by decide), loadedWord s 11 heap (by decide)]
  have pc30 : q30.pc = base + 120 := offsetNext base _ 29 pc29
  have minFlag : q30.pstate.c = decide (65536 ≤ heap.toNat) :=
    compareCarry _ _
  by_cases minOK : 65536 ≤ heap.toNat
  · let q31 := q30.advancePC
    have step30 : BeforeReturn (program base) q30 [observe q30 (.bCond .CC 264)] q31 := by
      apply BeforeReturn.atWord ⟨30, by decide⟩ (by exact code) (by exact running) pc30 (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_cc, minFlag, decide_eq_true minOK]; rfl
    have pc31 : q31.pc = base + 124 := offsetNext base q30 30 pc30
    let q32 := (q31.writeReg64 (.gpr 12) 1#64).advancePC
    have step31 : BeforeReturn (program base) q31 [observe q31 (.moveWide .W64 .MOVZ (.gpr 12) 1 0)] q32 := by
      apply BeforeReturn.atWord ⟨31, by decide⟩ (by exact code) (by exact running) pc31 (by decide +kernel)
      · intro r h
        cases h
      · rfl
    have pc32 : q32.pc = base + 128 := offsetNext base _ 31 pc31
    let q33 := (q32.writeReg64 (.gpr 12) 1099511627776#64).advancePC
    have step32 : BeforeReturn (program base) q32 [observe q32 (.bitfield .W64 .UBFM (.gpr 12) (.gpr 12) 24 23)] q33 := by
      apply BeforeReturn.atWord ⟨32, by decide⟩ (by exact code) (by exact running) pc32 (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_shift40, loadedWord _ 12 _ (by decide)]
        rfl
    have pc33 : q33.pc = base + 132 := offsetNext base _ 32 pc32
    have h33 : q33.readReg64 (.gpr 11) = heap := by
      simp (disch := decide) only [q33, q32, q31, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regFlags, loadedWord]
    let q34 := (q33.setPState (AddWithCarry64 heap (~~~1099511627776#64) true).2).advancePC
    have step33 : BeforeReturn (program base) q33 [observe q33 (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0)] q34 := by
      apply BeforeReturn.atWord ⟨33, by decide⟩ (by exact code) (by exact running) pc33 (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_cmpReg, loadedWord _ 12 _ (by decide), h33]
    have pc34 : q34.pc = base + 136 := offsetNext base _ 33 pc33
    have maxFlag : (q34.pstate.c && !q34.pstate.z) = decide (1099511627776 < heap.toNat) :=
      by simpa only [Bool.not_true, Bool.false_or] using upperFlags heap 1099511627776#64 true
    by_cases maxOK : heap.toNat ≤ 1099511627776
    · let q35 := q34.advancePC
      have step34 : BeforeReturn (program base) q34 [observe q34 (.bCond .HI 248)] q35 := by
        apply BeforeReturn.atWord ⟨34, by decide⟩ (by exact code) (by exact running) pc34 (by decide +kernel)
        · intro r h
          cases h
        · rw [show (Instr.bCond .HI 248) = .bCond (if true then .HI else .CS) 248 from rfl, eval_upperBranch]; simp only [Bool.not_true, Bool.false_or, maxFlag, decide_eq_false (Nat.not_lt.mpr maxOK), if_false, Bool.false_eq_true]; rfl
      have pc35 : q35.pc = base + 140 := offsetNext base q34 34 pc34
      have h35 : q35.readReg64 (.gpr 11) = heap := by
        simp (disch := decide) only [q35, q34, q33, q32, q31, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regFlags, loadedWord]
      let q36 := (q35.writeReg64 (.gpr 12) (heap - 1#64)).advancePC
      have step35 : BeforeReturn (program base) q35 [observe q35 (.addSubImm .W64 .SUB (.gpr 12) (.gpr 11) 1 false)] q36 := by
        apply BeforeReturn.atWord ⟨35, by decide⟩ (by exact code) (by exact running) pc35 (by decide +kernel)
        · intro r h
          cases h
        · change (q35.writeReg64 (.gpr 12)
              (AddWithCarry64 (q35.readReg64 (.gpr 11)) (~~~1#64) true).1).advancePC = _
          rw [h35, subOne]
      have pc36 : q36.pc = base + 144 := offsetNext base _ 35 pc35
      let q37 := (q36.setPState (andFlags heap (heap - 1#64))).advancePC
      have step36 : BeforeReturn (program base) q36 [observe q36 (.logicalShift .W64 .ANDS .xzr (.gpr 11) (.gpr 12) .LSL 0)] q37 := by
        apply BeforeReturn.atWord ⟨36, by decide⟩ (by exact code) (by exact running) pc36 (by decide +kernel)
        · intro r h
          cases h
        · rw [eval_ands, loadedWord _ 12 _ (by decide), regWriteOther _ 12 11 _ (by decide), h35]
      have pc37 : q37.pc = base + 148 := offsetNext base _ 36 pc36
      have bitFlag : q37.pstate.z = decide (heap &&& (heap - 1#64) = 0) :=
        by change (heap &&& (heap - 1#64) == 0#64) = _; apply Bool.eq_iff_iff.mpr; simp
      by_cases bitOK : heap &&& (heap - 1#64) = 0
      · let q38 := q37.advancePC
        have step37 : BeforeReturn (program base) q37 [observe q37 (.bCond .NE 236)] q38 := by
          apply BeforeReturn.atWord ⟨37, by decide⟩ (by exact code) (by exact running) pc37 (by decide +kernel)
          · intro r h
            cases h
          · rw [eval_ne, bitFlag, decide_eq_true bitOK]; rfl
        have pc38 : q38.pc = base + 152 := offsetNext base q37 37 pc37
        have valid : heapOK heap := ⟨minOK, maxOK,
          (powerTest_exact heap (Nat.lt_of_lt_of_le (by decide) minOK)).mp bitOK⟩
        refine ⟨_, q38, step27.join (step28.join (step29.join (step30.join (step31.join (step32.join (step33.join (step34.join (step35.join (step36.join (step37)))))))))), rfl, running, ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 11 ≤ 11)⟩
        · simp (disch := decide) only [q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags, loadedWord, heap]
        · rw [if_pos valid]
          exact pc38
      · let rejected := q37.setPC (q37.pc + 236)
        have fail : BeforeReturn (program base) q37 [observe q37 (.bCond .NE 236)] rejected := by
          apply BeforeReturn.atWord ⟨37, by decide⟩ (by exact code) (by exact running) pc37 (by decide +kernel)
          · intro r h
            cases h
          · rw [eval_ne, bitFlag, decide_eq_false bitOK]; rfl
        refine ⟨_, rejected, step27.join (step28.join (step29.join (step30.join (step31.join (step32.join (step33.join (step34.join (step35.join (step36.join (fail)))))))))), rfl, running, ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 11 ≤ 11)⟩
        · simp (disch := decide) only [rejected, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [rejected, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [rejected, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [rejected, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
        · simp (disch := decide) only [rejected, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags, loadedWord, heap]
        · rw [if_neg (fun h => bitOK ((powerTest_exact heap (Nat.lt_of_lt_of_le (by decide) h.1)).mpr h.2.2))]
          exact offsetJump base q37 37 236 pc37
    · let rejected := q34.setPC (q34.pc + 248)
      have fail : BeforeReturn (program base) q34 [observe q34 (.bCond .HI 248)] rejected := by
        apply BeforeReturn.atWord ⟨34, by decide⟩ (by exact code) (by exact running) pc34 (by decide +kernel)
        · intro r h
          cases h
        · rw [show (Instr.bCond .HI 248) = .bCond (if true then .HI else .CS) 248 from rfl, eval_upperBranch]; simp only [Bool.not_true, Bool.false_or, maxFlag, decide_eq_true (Nat.lt_of_not_ge maxOK), if_true]; rfl
      refine ⟨_, rejected, step27.join (step28.join (step29.join (step30.join (step31.join (step32.join (step33.join (fail))))))), rfl, running, ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 8 ≤ 11)⟩
      · simp (disch := decide) only [rejected, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
      · simp (disch := decide) only [rejected, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
      · simp (disch := decide) only [rejected, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
      · simp (disch := decide) only [rejected, q34, q33, q32, q31, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
      · simp (disch := decide) only [rejected, q34, q33, q32, q31, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags, loadedWord, heap]
      · rw [if_neg (fun h => maxOK h.2.1)]
        exact offsetJump base q34 34 248 pc34
  · let rejected := q30.setPC (q30.pc + 264)
    have fail : BeforeReturn (program base) q30 [observe q30 (.bCond .CC 264)] rejected := by
      apply BeforeReturn.atWord ⟨30, by decide⟩ (by exact code) (by exact running) pc30 (by decide +kernel)
      · intro r h
        cases h
      · rw [eval_cc, minFlag, decide_eq_false minOK]; rfl
    refine ⟨_, rejected, step27.join (step28.join (step29.join (fail))), rfl, running, ?_, ?_, ?_, ?_, ?_, ?_, (by decide : 4 ≤ 11)⟩
    · simp (disch := decide) only [rejected, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
    · simp (disch := decide) only [rejected, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
    · simp (disch := decide) only [rejected, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
    · simp (disch := decide) only [rejected, q30, q29, q28, configPtr, outputPtr, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags]
    · simp (disch := decide) only [rejected, q30, q29, q28, beforeAdvanceRegOther, beforeAdvanceReg, regAdvance, regPC, regFlags, loadedWord, heap]
    · rw [if_neg (fun h => minOK h.1)]
      exact offsetJump base q30 30 264 pc30

private def badUpper (inclusive : Bool) (limit value : Address) : Prop :=
  if inclusive then limit.toNat < value.toNat else limit.toNat ≤ value.toNat

private instance (b : Bool) (limit value : Address) : Decidable (badUpper b limit value) := by
  unfold badUpper
  infer_instance

/-- A validation path either continues to the next check or reaches the
shared malformed status block. Values outside the two scratch registers are
preserved. -/
private structure Guarded (base : Address) (start : State) (target : Nat)
    (failed : Prop) [Decidable failed] (maxSteps : Nat) where
  trace : List Observation
  result : State
  path : BeforeReturn (program base) start trace result
  pc : result.pc = base + if failed then 384 else BitVec.ofNat 64 target
  regs : ∀ r : BitVec 5, r ≠ 12#5 → r ≠ 13#5 →
    result.readReg64 (.gpr r) = start.readReg64 (.gpr r)
  memory : result.mem = start.mem
  running : result.status = start.status
  steps : trace.length ≤ maxSteps

private theorem Guarded.reads {base : Address} {start : State} {target maxSteps : Nat}
    {failed : Prop} [Decidable failed] (path : Guarded base start target failed maxSteps)
    (off : Nat) (granted : start.mem.canRead (configPtr start + BitVec.ofNat 64 off) 8 = true) :
    path.result.mem.canRead (configPtr path.result + BitVec.ofNat 64 off) 8 = true := by
  change path.result.mem.canRead (path.result.readReg64 (.gpr 0) + BitVec.ofNat 64 off) 8 = true
  rw [path.memory, path.regs 0 (by decide) (by decide)]
  exact granted

private def Guarded.recheck {base : Address} {s : State} {target steps : Nat}
    {failed alternative : Prop} [Decidable failed] [Decidable alternative]
    (guard : Guarded base s target failed steps) (same : failed ↔ alternative) :
    Guarded base s target alternative steps where
  trace := guard.trace
  result := guard.result
  path := guard.path
  pc := by
    rw [guard.pc]
    by_cases h : failed
    · rw [if_pos h, if_pos (same.mp h)]
    · rw [if_neg h, if_neg (fun k => h (same.mpr k))]
  regs := guard.regs
  memory := guard.memory
  running := guard.running
  steps := guard.steps

private def Guarded.stopped {base : Address} {s : State} {firstTarget len : Nat} {bad : Prop}
    [Decidable bad] (p : Guarded base s firstTarget bad len) (failed : bad)
    (target extra : Nat) (newBad : Prop) [Decidable newBad] (stillBad : newBad) :
    Guarded base s target newBad (len + extra) where
  trace := p.trace
  result := p.result
  path := p.path
  pc := by rw [p.pc, if_pos failed, if_pos stillBad]
  regs := p.regs
  memory := p.memory
  running := p.running
  steps := Nat.le_trans p.steps (Nat.le_add_right _ _)

private def Guarded.progress {base : Address} {s : State} {firstTarget nextTarget len nextLen : Nat}
    {firstBad secondBad : Prop} [Decidable firstBad] [Decidable secondBad]
    (p : Guarded base s firstTarget firstBad len) (pass : ¬firstBad)
    (q : Guarded base p.result nextTarget secondBad nextLen) :
    Guarded base s nextTarget (firstBad ∨ secondBad) (len + nextLen) where
  trace := p.trace ++ q.trace
  result := q.result
  path := p.path.join q.path
  pc := by
    rw [q.pc]
    by_cases n : secondBad
    · rw [if_pos n, if_pos (Or.inr n)]
    · rw [if_neg n, if_neg (fun h => h.elim pass n)]
  regs := fun r a b => (q.regs r a b).trans (p.regs r a b)
  memory := q.memory.trans p.memory
  running := q.running.trans p.running
  steps := by rw [List.length_append]; exact Nat.add_le_add p.steps q.steps

private theorem Guarded.sameWord {base : Address} {s : State} {target len : Nat} {bad : Prop}
    [Decidable bad] (p : Guarded base s target bad len) (off : Nat) :
    p.result.mem.read64 (configPtr p.result + BitVec.ofNat 64 off) =
      s.mem.read64 (configPtr s + BitVec.ofNat 64 off) := by
  have c : configPtr p.result = configPtr s := p.regs 0 (by decide) (by decide)
  rw [p.memory, c]

private theorem Guarded.sameRead {base : Address} {s : State} {target len : Nat} {bad : Prop}
    [Decidable bad] (p : Guarded base s target bad len) (off : Nat) :
    readWord (byteAt p.result (configPtr p.result)) off = readWord (byteAt s (configPtr s)) off := by
  rw [readWord_at, readWord_at, p.sameWord]

private theorem Guarded.concat {base : Address} {s : State} {firstTarget secondTarget firstLen secondLen : Nat}
    {firstBad secondBad : Prop} [Decidable firstBad] [Decidable secondBad]
    (head : Guarded base s firstTarget firstBad firstLen)
    (tail : ¬firstBad → Nonempty (Guarded base head.result secondTarget secondBad secondLen)) :
    Nonempty (Guarded base s secondTarget (firstBad ∨ secondBad) (firstLen + secondLen)) := by
  by_cases bad : firstBad
  · refine ⟨⟨head.trace, head.result, head.path, ?_, head.regs, head.memory, head.running, ?_⟩⟩
    · rw [head.pc, if_pos bad, if_pos (Or.inl bad)]
    · exact Nat.le_trans head.steps (Nat.le_add_right firstLen secondLen)
  · obtain ⟨next⟩ := tail bad
    refine ⟨⟨head.trace ++ next.trace, next.result, head.path.join next.path, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [next.pc]
      by_cases n : secondBad
      · rw [if_pos n, if_pos (Or.inr n)]
      · rw [if_neg n, if_neg (fun h => h.elim bad n)]
    · intro r r12 r13
      exact (next.regs r r12 r13).trans (head.regs r r12 r13)
    · exact next.memory.trans head.memory
    · exact next.running.trans head.running
    · rw [List.length_append]
      exact Nat.add_le_add head.steps next.steps

private theorem cmpUpper {base : Address} {s : State} (i jump : Nat) (hi : i + 1 < words.length)
    (target : 4 * (i + 1) + jump = 384) (inclusive : Bool)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (cmp : decode (words[i]'(by omega)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0))
    (branch : decode words[i + 1] =
      some (.bCond (if inclusive then .HI else .CS) (BitVec.ofNat 64 jump))) :
    ∃ q : Guarded base s (4 * (i + 2))
        (badUpper inclusive (s.readReg64 (.gpr 13)) (s.readReg64 (.gpr 12))) 2,
      ∀ r, q.result.readReg64 r = s.readReg64 r := by
  let x := s.readReg64 (.gpr 12)
  let y := s.readReg64 (.gpr 13)
  let t := (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  have first : BeforeReturn (program base) s [observe s
      (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0)] t :=
    BeforeReturn.atWord ⟨i, by omega⟩ code running pc cmp
      (fun _ e => by cases e) (eval_cmpReg base s 12 13)
  have tpc : t.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := offsetNext base _ i pc
  let failed := badUpper inclusive y x
  let u := if failed then t.setPC (t.pc + BitVec.ofNat 64 jump) else t.advancePC
  have cond : (t.pstate.c && (!inclusive || !t.pstate.z)) = decide failed :=
    upperFlags _ _ _
  have second : BeforeReturn (program base) t [observe t
      (.bCond (if inclusive then .HI else .CS) (BitVec.ofNat 64 jump))] u := by
    apply BeforeReturn.atWord ⟨i + 1, hi⟩ (by exact code) (by exact running) tpc branch
    · intro r e
      cases e
    · rw [eval_upperBranch, cond]
      simp only [u, decide_eq_true_eq]
  have same (r : Reg) : u.readReg64 r = s.readReg64 r := by
    dsimp only [u]
    split
    · rw [regPC, regAdvance, regFlags]
    · rw [regAdvance, regAdvance, regFlags]
  refine ⟨⟨_, u, first.join second, ?_, fun r _ _ => same (.gpr r), ?_, ?_,
    (by decide : 2 ≤ 2)⟩, same⟩
  · change u.pc = base + if failed then 384 else _
    by_cases bad : failed
    · rw [if_pos bad]
      have jp := offsetJump base t (i + 1) jump tpc
      rw [target] at jp
      simpa only [u, if_pos bad] using jp
    · rw [if_neg bad]
      simpa only [u, if_neg bad] using offsetNext base t (i + 1) tpc
  · dsimp only [u]; split <;> rfl
  · dsimp only [u]; split <;> rfl

private theorem readUpper {base : Address} {s : State} (i off jump : Nat)
    (hi : i + 2 < words.length) (target : 4 * (i + 2) + jump = 384)
    (inclusive : Bool) (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (readable : s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true)
    (load : decode (words[i]'(by omega)) = some (.ldr .W64 .X64 false (.gpr 12)
      (.Offset (.gpr 0) (BitVec.ofNat 64 off))))
    (cmp : decode (words[i + 1]'(by omega)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0))
    (branch : decode words[i + 2] =
      some (.bCond (if inclusive then .HI else .CS) (BitVec.ofNat 64 jump))) :
    let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
    ∃ p : Guarded base s (4 * (i + 3)) (badUpper inclusive (s.readReg64 (.gpr 13)) v) 3,
      p.result.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) := by
  let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
  let t := (s.writeReg64 (.gpr 12) v).advancePC
  have first : BeforeReturn (program base) s
      [observe s (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) (BitVec.ofNat 64 off)))] t :=
    BeforeReturn.atWord ⟨i, by omega⟩ code running pc load (fun _ e => by cases e)
      (eval_load base s 0 12 _ readable)
  have tpc : t.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := offsetNext base _ i pc
  obtain ⟨tail, allRegs⟩ := cmpUpper (s := t) (i + 1) jump (by omega) (by simpa [Nat.add_assoc] using target)
    inclusive (by exact code) (by exact running) tpc cmp branch
  have x : t.readReg64 (.gpr 12) = v := loadedWord s 12 v (by decide)
  have y : t.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) := regWriteOther s 12 13 v (by decide)
  have pcResult : tail.result.pc = base + if badUpper inclusive (s.readReg64 (.gpr 13)) v
      then 384 else BitVec.ofNat 64 (4 * (i + 3)) := by
    rw [tail.pc, x, y]
  refine ⟨⟨_, tail.result, first.join tail.path, pcResult, ?_, tail.memory, tail.running, ?_⟩,
    (allRegs (.gpr 13)).trans y⟩
  · intro r h _
    exact (allRegs (.gpr r)).trans (regWriteOther s 12 r v h)
  · simp only [List.cons_append, List.nil_append, List.length_cons]
    exact Nat.succ_le_succ tail.steps

/-- Each of the three flow-control counters is checked against the same
exclusive upper bound, with the first rejection skipping the remaining loads. -/
theorem flowBounds {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 216)
    (limit : s.readReg64 (.gpr 13) = 1152921504606846976#64)
    (readable : ∀ off : Nat, off ∈ ([104, 112, 120] : List Nat) →
      s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true) :
    let maximum : Address := 1152921504606846976#64
    let exceeds (off : Nat) := badUpper false maximum (s.mem.read64 (configPtr s + BitVec.ofNat 64 off))
    Nonempty (Guarded base s 252 (exceeds 104 ∨ (exceeds 112 ∨ exceeds 120)) 9) := by
  let maximum : Address := 1152921504606846976#64
  let exceeds (off : Nat) := badUpper false maximum (s.mem.read64 (configPtr s + BitVec.ofNat 64 off))
  obtain ⟨first, limit1⟩ := readUpper (s := s) 54 104 160 (by decide) (by decide) false
    code running pc (readable 104 (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have adjust1 : badUpper false (s.readReg64 (.gpr 13))
      (s.mem.read64 (configPtr s + BitVec.ofNat 64 104)) ↔ exceeds 104 := by
    rw [limit]
  let p1 := first.recheck adjust1
  change Nonempty (Guarded base s 252 (exceeds 104 ∨ (exceeds 112 ∨ exceeds 120)) (3 + 6))
  apply p1.concat (secondLen := 6)
  intro firstOK
  have pc1 : p1.result.pc = base + 228 := by simpa only [if_neg firstOK] using p1.pc
  have code1 : HasImage base p1.result.mem := by rw [p1.memory]; exact code
  have run1 := p1.running.trans running
  obtain ⟨second, limit2⟩ := readUpper (s := p1.result) 57 112 148 (by decide) (by decide) false
    code1 run1 pc1 (p1.reads 112 (readable 112 (by decide)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have v2 : p1.result.mem.read64 (configPtr p1.result + BitVec.ofNat 64 112) =
      s.mem.read64 (configPtr s + BitVec.ofNat 64 112) := by
    rw [p1.memory]
    congr 2
    exact p1.regs 0 (by decide) (by decide)
  have adjust2 : badUpper false (p1.result.readReg64 (.gpr 13))
      (p1.result.mem.read64 (configPtr p1.result + BitVec.ofNat 64 112)) ↔ exceeds 112 := by
    rw [v2]
    change badUpper false (first.result.readReg64 (.gpr 13)) _ ↔ _
    rw [limit1, limit]
  let p2 := second.recheck adjust2
  apply p2.concat (secondLen := 3)
  intro secondOK
  have pc2 : p2.result.pc = base + 240 := by simpa only [if_neg secondOK] using p2.pc
  have code2 : HasImage base p2.result.mem := by rw [p2.memory]; exact code1
  have run2 := p2.running.trans run1
  obtain ⟨third, _⟩ := readUpper (s := p2.result) 60 120 136 (by decide) (by decide) false
    code2 run2 pc2 (p2.reads 120 (p1.reads 120 (readable 120 (by decide))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have v3 : p2.result.mem.read64 (configPtr p2.result + BitVec.ofNat 64 120) =
      s.mem.read64 (configPtr s + BitVec.ofNat 64 120) := by
    rw [p2.memory, p1.memory]
    congr 2
    exact (p2.regs 0 (by decide) (by decide)).trans (p1.regs 0 (by decide) (by decide))
  have limit3 : p2.result.readReg64 (.gpr 13) = maximum := limit2.trans (limit1.trans limit)
  have adjust3 : badUpper false (p2.result.readReg64 (.gpr 13))
      (p2.result.mem.read64 (configPtr p2.result + BitVec.ofNat 64 120)) ↔ exceeds 120 := by
    rw [limit3, v3]
  exact ⟨third.recheck adjust3⟩

private theorem eval_shift60 (base : Address) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM (.gpr 13) (.gpr 13) 4 3) s =
      (s.writeReg64 (.gpr 13) (s.readReg64 (.gpr 13) <<< 60)).advancePC := rfl

/-- The native flow-count bound is materialized before the first comparison. -/
theorem flowBoundSetup {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 208) :
    ∃ p : Guarded base s 216 False 2, p.result.readReg64 (.gpr 13) = 1152921504606846976#64 := by
  let a := (s.writeReg64 (.gpr 13) 1#64).advancePC
  let t := (a.writeReg64 (.gpr 13) 1152921504606846976#64).advancePC
  have first : BeforeReturn (program base) s [observe s (.moveWide .W64 .MOVZ (.gpr 13) 1 0)] a :=
    BeforeReturn.atWord ⟨52, by decide⟩ code running pc (by decide +kernel)
      (fun _ e => by cases e) rfl
  have apc : a.pc = base + 212 := offsetNext base _ 52 pc
  have second : BeforeReturn (program base) a [observe a (.bitfield .W64 .UBFM (.gpr 13) (.gpr 13) 4 3)] t := by
    apply BeforeReturn.atWord ⟨53, by decide⟩ (by exact code) (by exact running) apc (by decide +kernel)
    · intro r e
      cases e
    · rw [eval_shift60, loadedWord s 13 1#64 (by decide)]
      rfl
  refine ⟨⟨_, t, first.join second, ?_, ?_, rfl, rfl, (by decide : 2 ≤ 2)⟩, ?_⟩
  · simp only [if_false]
    exact offsetNext base _ 53 apc
  · intro r _ h
    exact (regWriteOther a 13 r _ h).trans (regWriteOther s 13 r _ h)
  · exact loadedWord a 13 _ (by decide)

private theorem readNonzero {base : Address} {s : State} (i off jump : Nat)
    (hi : i + 1 < words.length) (target : 4 * (i + 1) + jump = 384)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (readable : s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true)
    (load : decode (words[i]'(by omega)) = some (.ldr .W64 .X64 false (.gpr 12)
      (.Offset (.gpr 0) (BitVec.ofNat 64 off))))
    (branch : decode words[i + 1] = some (.cbz .W64 false (.gpr 12) (BitVec.ofNat 64 jump))) :
    let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
    ∃ p : Guarded base s (4 * (i + 2)) (v = 0) 2,
      p.result.readReg64 (.gpr 12) = v ∧ p.result.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) := by
  let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
  let a := (s.writeReg64 (.gpr 12) v).advancePC
  let t := if v = 0 then a.setPC (a.pc + BitVec.ofNat 64 jump) else a.advancePC
  have first : BeforeReturn (program base) s
      [observe s (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) (BitVec.ofNat 64 off)))] a :=
    BeforeReturn.atWord ⟨i, by omega⟩ code running pc load (fun _ e => by cases e)
      (eval_load base s 0 12 _ readable)
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := offsetNext base _ i pc
  have second : BeforeReturn (program base) a
      [observe a (.cbz .W64 false (.gpr 12) (BitVec.ofNat 64 jump))] t := by
    apply BeforeReturn.atWord ⟨i + 1, hi⟩ (by exact code) (by exact running) apc branch
    · intro r e
      cases e
    · rw [eval_zeroBranch, loadedWord s 12 v (by decide)]
  have reg (r : Reg) : t.readReg64 r = a.readReg64 r := by
    dsimp only [t]; split
    · exact regPC _ _ _
    · exact regAdvance _ _
  refine ⟨⟨_, t, first.join second, ?_, ?_, ?_, ?_, (by decide : 2 ≤ 2)⟩, ?_, ?_⟩
  · change t.pc = base + if v = 0 then 384 else _
    by_cases bad : v = 0
    · rw [if_pos bad]
      have jp := offsetJump base a (i + 1) jump apc
      rw [target] at jp
      simpa only [t, if_pos bad] using jp
    · rw [if_neg bad]
      simpa only [t, if_neg bad] using offsetNext base a (i + 1) apc
  · intro r h _
    exact (reg (.gpr r)).trans (regWriteOther s 12 r v h)
  · dsimp only [t]; split <;> rfl
  · dsimp only [t]; split <;> rfl
  · exact (reg (.gpr 12)).trans (loadedWord s 12 v (by decide))
  · exact (reg (.gpr 13)).trans (regWriteOther s 12 13 v (by decide))

/-- A zero stream queue limit takes the malformed branch. -/
theorem streamQueueCheck {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 252)
    (readable : s.mem.canRead (configPtr s + 128) 8 = true) :
    Nonempty (Guarded base s 260 (readWord (byteAt s (configPtr s)) 128 = 0) 2) := by
  obtain ⟨path, _, _⟩ := readNonzero (s := s) 63 128 128 (by decide) (by decide) code running pc readable
    (by decide +kernel) (by decide +kernel)
  have classify : s.mem.read64 (configPtr s + BitVec.ofNat 64 128) = 0 ↔
      readWord (byteAt s (configPtr s)) 128 = 0 := by
    rw [readWord_at]
    exact eqZero _
  exact ⟨path.recheck classify⟩

private theorem movKeep (base : Address) (s : State) (d : BitVec 5) (n : BitVec 16) (k : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVK (.gpr d) n k) s =
      (s.writeReg64 (.gpr d)
        ((s.readReg64 (.gpr d) &&& ~~~(0xffff#64 <<< k)) ||| (n.zeroExtend 64 <<< k))).advancePC := rfl

set_option maxHeartbeats 750000 in
/-- The idle check loads its word and materializes the timer upper bound. -/
theorem idleBound {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 152)
    (readable : s.mem.canRead (configPtr s + 80) 8 = true) :
    let limit : Address := 1099511627776#64
    ∃ p : Guarded base s 180 (2^40 ≤ (s.mem.read64 (configPtr s + 80)).toNat) 7,
      p.result.readReg64 (.gpr 13) = limit := by
  let idle := s.mem.read64 (configPtr s + 80)
  let limit : Address := 1099511627776#64
  let b39 := (s.writeReg64 (.gpr 12) idle).advancePC
  have step38 : BeforeReturn (program base) s [observe s (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) 80))] b39 := by
    apply BeforeReturn.atWord ⟨38, by decide⟩ (by exact code) (by exact running) pc (by decide +kernel)
    · intro r e
      cases e
    · exact eval_load base s 0 12 80 readable
  have pc39 : b39.pc = base + 156 := offsetNext base _ 38 pc
  let b40 := (b39.writeReg64 (.gpr 13) 0#64).advancePC
  have step39 : BeforeReturn (program base) b39 [observe b39 (.moveWide .W64 .MOVZ (.gpr 13) 0 0)] b40 := by
    apply BeforeReturn.atWord ⟨39, by decide⟩ (by exact code) (by exact running) pc39 (by decide +kernel)
    · intro r e
      cases e
    · rfl
  have pc40 : b40.pc = base + 160 := offsetNext base _ 39 pc39
  let b41 := (b40.writeReg64 (.gpr 13) 0#64).advancePC
  have step40 : BeforeReturn (program base) b40 [observe b40 (.moveWide .W64 .MOVK (.gpr 13) 0 16)] b41 := by
    apply BeforeReturn.atWord ⟨40, by decide⟩ (by exact code) (by exact running) pc40 (by decide +kernel)
    · intro r e
      cases e
    · rw [movKeep, loadedWord _ 13 _ (by decide)]; rfl
  have pc41 : b41.pc = base + 164 := offsetNext base _ 40 pc40
  let b42 := (b41.writeReg64 (.gpr 13) limit).advancePC
  have step41 : BeforeReturn (program base) b41 [observe b41 (.moveWide .W64 .MOVK (.gpr 13) 256 32)] b42 := by
    apply BeforeReturn.atWord ⟨41, by decide⟩ (by exact code) (by exact running) pc41 (by decide +kernel)
    · intro r e
      cases e
    · rw [movKeep, loadedWord _ 13 _ (by decide)]; rfl
  have pc42 : b42.pc = base + 168 := offsetNext base _ 41 pc41
  let b43 := (b42.writeReg64 (.gpr 13) limit).advancePC
  have step42 : BeforeReturn (program base) b42 [observe b42 (.moveWide .W64 .MOVK (.gpr 13) 0 48)] b43 := by
    apply BeforeReturn.atWord ⟨42, by decide⟩ (by exact code) (by exact running) pc42 (by decide +kernel)
    · intro r e
      cases e
    · rw [movKeep, loadedWord _ 13 _ (by decide)]
      rw [show (limit &&& ~~~(65535#64 <<< 48)) ||| ((0 : BitVec 16).zeroExtend 64 <<< 48) = limit by decide]
  have pc43 : b43.pc = base + 172 := offsetNext base _ 42 pc42
  obtain ⟨checked, stable⟩ := cmpUpper (base := base) (s := b43) 43 208 (by decide) (by decide) false
    (by exact code) (by exact running) pc43 (by decide +kernel) (by decide +kernel)
  have bound : b43.readReg64 (.gpr 13) = limit := loadedWord b42 13 limit (by decide)
  have idleReg : b43.readReg64 (.gpr 12) = idle := by
    simp (disch := decide) only [b43, b42, b41, b40, b39, regAdvance,
      beforeAdvanceRegOther, beforeAdvanceReg]
  have cond : badUpper false (b43.readReg64 (.gpr 13)) (b43.readReg64 (.gpr 12)) ↔
      2^40 ≤ (s.mem.read64 (configPtr s + 80)).toNat := by
    rw [bound, idleReg]
    rfl
  let path : Guarded base b43 180 (2^40 ≤ (s.mem.read64 (configPtr s + 80)).toNat) 2 := checked.recheck cond
  let start := step38.join (step39.join (step40.join (step41.join step42)))
  have keeps : path.result.readReg64 (.gpr 13) = limit := (stable (.gpr 13)).trans bound
  change ∃ p : Guarded base s 180 (2^40 ≤ (s.mem.read64 (configPtr s + 80)).toNat) 7,
    p.result.readReg64 (.gpr 13) = limit
  refine ⟨⟨_, path.result, start.join path.path, path.pc, ?_, path.memory, path.running, ?_⟩, keeps⟩
  · intro r h12 h13
    have same := path.regs r h12 h13
    exact same.trans ((regWriteOther b42 13 r limit h13).trans
      ((regWriteOther b41 13 r limit h13).trans ((regWriteOther b40 13 r 0 h13).trans
      ((regWriteOther b39 13 r 0 h13).trans (regWriteOther s 12 r idle h12)))))
  · rw [List.length_append]
    exact Nat.add_le_add (by decide : 5 ≤ 5) path.steps

set_option maxHeartbeats 750000 in
/-- Handshake timeout must be nonzero and below the timer upper bound. -/
theorem handshakeBound {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 180)
    (timerLimit : s.readReg64 (.gpr 13) = 1099511627776#64)
    (readable : s.mem.canRead (configPtr s + 88) 8 = true) :
    let v := (s.mem.read64 (configPtr s + 88)).toNat
    ∃ p : Guarded base s 196 (v = 0 ∨ 2^40 ≤ v) 4,
      p.result.readReg64 (.gpr 13) = 1099511627776#64 := by
  let v := (s.mem.read64 (configPtr s + 88)).toNat
  obtain ⟨nonzero, value, bound⟩ := readNonzero (s := s) 45 88 200 (by decide) (by decide)
    code running pc readable (by decide +kernel) (by decide +kernel)
  have vEq : v = (s.mem.read64 (configPtr s + BitVec.ofNat 64 88)).toNat := rfl
  have classify : s.mem.read64 (configPtr s + BitVec.ofNat 64 88) = 0 ↔ v = 0 :=
    (eqZero _).trans (by rw [vEq])
  let first : Guarded base s 188 (v = 0) 2 := nonzero.recheck classify
  change ∃ p : Guarded base s 196 (v = 0 ∨ 2^40 ≤ v) (2 + 2),
    p.result.readReg64 (.gpr 13) = 1099511627776#64
  by_cases nonzeroBad : v = 0
  · exact ⟨first.stopped nonzeroBad 196 2 _ (Or.inl nonzeroBad), bound.trans timerLimit⟩
  have nonzeroOK := nonzeroBad
  have nextPC : first.result.pc = base + 188 := by
    simpa only [if_neg nonzeroOK] using first.pc
  have loaded : HasImage base first.result.mem := by rw [first.memory]; exact code
  obtain ⟨second, kept⟩ := cmpUpper (base := base) (s := first.result) 47 192 (by decide) (by decide) false
    loaded (first.running.trans running) nextPC (by decide +kernel) (by decide +kernel)
  have val : first.result.readReg64 (.gpr 12) = s.mem.read64 (configPtr s + BitVec.ofNat 64 88) := value
  have lim : first.result.readReg64 (.gpr 13) = 1099511627776#64 := bound.trans timerLimit
  have same : badUpper false (first.result.readReg64 (.gpr 13)) (first.result.readReg64 (.gpr 12)) ↔
      2^40 ≤ v := by
    rw [val, lim, vEq]
    rfl
  exact ⟨first.progress nonzeroOK (second.recheck same), (kept (.gpr 13)).trans lim⟩

/-- Keep-alive timeout may be zero and shares the exclusive timer bound. -/
theorem keepAliveBound {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 196)
    (timerLimit : s.readReg64 (.gpr 13) = 1099511627776#64)
    (readable : s.mem.canRead (configPtr s + 96) 8 = true) :
    Nonempty (Guarded base s 208 (2^40 ≤ (s.mem.read64 (configPtr s + BitVec.ofNat 64 96)).toNat) 3) := by
  obtain ⟨path, _⟩ := readUpper (base := base) (s := s) 49 96 180 (by decide) (by decide) false
    code running pc readable (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cond : badUpper false (s.readReg64 (.gpr 13))
      (s.mem.read64 (configPtr s + BitVec.ofNat 64 96)) ↔
      2^40 ≤ (s.mem.read64 (configPtr s + BitVec.ofNat 64 96)).toNat := by
    rw [timerLimit]
    rfl
  exact ⟨path.recheck cond⟩

private def badImmediate (lower : Bool) (limit value : Address) : Prop :=
  if lower then value.toNat < limit.toNat else limit.toNat < value.toNat

private instance (b : Bool) (limit v : Address) : Decidable (badImmediate b limit v) := by
  unfold badImmediate
  infer_instance

private theorem eval_immBranch (base : Address) (s : State) (i : Address) (lower : Bool) :
    (program base).evalInst (.bCond (if lower then .CC else .HI) i) s =
      if (if lower then !s.pstate.c else s.pstate.c && !s.pstate.z)
      then s.setPC (s.pc + i) else s.advancePC := by
  cases lower <;> cases c : s.pstate.c <;> cases z : s.pstate.z <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, c, z]

private theorem flagsImmediate (v n : Address) (lower : Bool) :
    let f := (AddWithCarry64 v (~~~n) true).2
    (if lower then !f.c else f.c && !f.z) = decide (badImmediate lower n v) := by
  cases lower
  · simpa only [Bool.false_eq_true, if_false, badImmediate, Bool.not_true, Bool.false_or] using
      upperFlags v n true
  · simp only [if_true, badImmediate, compareCarry]
    by_cases h : n.toNat ≤ v.toNat
    · rw [decide_eq_true h, decide_eq_false (Nat.not_lt.mpr h)]
      rfl
    · rw [decide_eq_false h, decide_eq_true (Nat.lt_of_not_ge h)]
      rfl

private theorem readImmediate {base : Address} {s : State} (i off jump : Nat)
    (hi : i + 2 < words.length) (target : 4 * (i + 2) + jump = 384)
    (lower : Bool) (n : BitVec 12) (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (readable : s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true)
    (load : decode (words[i]'(by omega)) = some (.ldr .W64 .X64 false (.gpr 12)
      (.Offset (.gpr 0) (BitVec.ofNat 64 off))))
    (cmp : decode (words[i + 1]'(by omega)) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 12) n false))
    (branch : decode words[i + 2] =
      some (.bCond (if lower then .CC else .HI) (BitVec.ofNat 64 jump))) :
    let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
    ∃ p : Guarded base s (4 * (i + 3)) (badImmediate lower (n.zeroExtend 64) v) 3,
      p.result.readReg64 (.gpr 12) = v := by
  let addr := configPtr s + BitVec.ofNat 64 off
  let v := s.mem.read64 addr
  obtain ⟨trace, start, len⟩ := readCompare (s := s) i (by omega) 0 12 (by decide)
    (BitVec.ofNat 64 off) n code running pc readable load cmp
  let a := body s addr 12 n
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (i + 2)) := by
    rw [bodyPosition, pc, BitVec.add_assoc]
    simp [Nat.mul_add, BitVec.ofNat_add]
  let failed := badImmediate lower (n.zeroExtend 64) v
  let t := if failed then a.setPC (a.pc + BitVec.ofNat 64 jump) else a.advancePC
  have flags : (if lower then !a.pstate.c else a.pstate.c && !a.pstate.z) = decide failed :=
    flagsImmediate v (n.zeroExtend 64) lower
  have tail : BeforeReturn (program base) a [observe a
      (.bCond (if lower then .CC else .HI) (BitVec.ofNat 64 jump))] t := by
    apply BeforeReturn.atWord ⟨i + 2, hi⟩ (by exact code) (by exact running) apc branch
    · intro r e
      cases e
    · rw [eval_immBranch, flags]
      simp only [t, decide_eq_true_eq]
  have reg (r : Reg) : t.readReg64 r = a.readReg64 r := by
    dsimp only [t]; split
    · exact regPC _ _ _
    · exact regAdvance _ _
  refine ⟨⟨_, t, start.join tail, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change t.pc = base + if failed then 384 else _
    by_cases bad : failed
    · rw [if_pos bad]
      have jp := offsetJump base a (i + 2) jump apc
      rw [target] at jp
      simpa only [t, if_pos bad] using jp
    · rw [if_neg bad]
      simpa only [t, if_neg bad] using offsetNext base a (i + 2) apc
  · intro r h _
    exact (reg (.gpr r)).trans (bodyReg s addr 12 r n h)
  · dsimp only [t]; split <;> rfl
  · dsimp only [t]; split <;> rfl
  · simp [len]
  · exact (reg (.gpr 12)).trans (loadedWord s 12 v (by decide))

/-- The flag value may consist only of the accept bit. -/
theorem flagCheck {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 260)
    (readable : s.mem.canRead (configPtr s + 136) 8 = true) :
    Nonempty (Guarded base s 272 (1 < readWord (byteAt s (configPtr s)) 136) 3) := by
  obtain ⟨p, _⟩ := readImmediate (base := base) 65 136 116 (by decide) (by decide) false 1
    code running pc readable (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have same : badImmediate false 1#64 (s.mem.read64 (configPtr s + BitVec.ofNat 64 136)) ↔
      1 < readWord (byteAt s (configPtr s)) 136 := by rw [readWord_at]; rfl
  exact ⟨p.recheck same⟩

private theorem loadMove {base : Address} {s : State} (i off : Nat) (hi : i + 1 < words.length)
    (n : BitVec 16) (shift : Nat) (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (readable : s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true)
    (load : decode (words[i]'(by omega)) = some (.ldr .W64 .X64 false (.gpr 12)
      (.Offset (.gpr 0) (BitVec.ofNat 64 off))))
    (move : decode words[i + 1] = some (.moveWide .W64 .MOVZ (.gpr 13) n shift)) :
    ∃ p : Guarded base s (4 * (i + 2)) False 2,
      p.result.readReg64 (.gpr 12) = s.mem.read64 (configPtr s + BitVec.ofNat 64 off) ∧
      p.result.readReg64 (.gpr 13) = n.zeroExtend 64 <<< shift := by
  let v := s.mem.read64 (configPtr s + BitVec.ofNat 64 off)
  let a := (s.writeReg64 (.gpr 12) v).advancePC
  let t := (a.writeReg64 (.gpr 13) (n.zeroExtend 64 <<< shift)).advancePC
  have first : BeforeReturn (program base) s
      [observe s (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 0) (BitVec.ofNat 64 off)))] a :=
    BeforeReturn.atWord ⟨i, by omega⟩ code running pc load (fun _ e => by cases e)
      (eval_load base s 0 12 _ readable)
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := offsetNext base _ i pc
  have last : BeforeReturn (program base) a
      [observe a (.moveWide .W64 .MOVZ (.gpr 13) n shift)] t :=
    BeforeReturn.atWord ⟨i + 1, hi⟩ (by exact code) (by exact running) apc move
      (fun _ e => by cases e) (movZero base a 13 n shift)
  refine ⟨⟨_, t, first.join last, ?_, ?_, rfl, rfl, (by decide : 2 ≤ 2)⟩,
    ?_, loadedWord a 13 _ (by decide)⟩
  · simp only [if_false]
    exact offsetNext base _ (i + 1) apc
  · intro r h12 h13
    exact (regWriteOther a 13 r _ h13).trans (regWriteOther s 12 r _ h12)
  · exact (regWriteOther a 13 12 _ (by decide)).trans (loadedWord s 12 v (by decide))

/-- The key update count is strictly below the 23-bit bound. -/
theorem keyUpdateCheck {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 272)
    (readable : s.mem.canRead (configPtr s + 184) 8 = true) :
    Nonempty (Guarded base s 288 (2^23 ≤ readWord (byteAt s (configPtr s)) 184) 4) := by
  obtain ⟨setup, value, limit⟩ := loadMove (s := s) 68 184 (by decide) 128 16
    code running pc readable (by decide +kernel) (by decide +kernel)
  have pos : setup.result.pc = base + 280 := by simpa only [if_false] using setup.pc
  obtain ⟨p, _⟩ := cmpUpper (base := base) (s := setup.result) 70 100 (by decide) (by decide) false
    (by rw [setup.memory]; exact code) (setup.running.trans running) pos (by decide +kernel) (by decide +kernel)
  have bad : badUpper false (setup.result.readReg64 (.gpr 13))
      (setup.result.readReg64 (.gpr 12)) ↔ 2^23 ≤ readWord (byteAt s (configPtr s)) 184 := by
    rw [limit, value, readWord_at]
    rfl
  let check := p.recheck bad
  refine ⟨⟨_, check.result, setup.path.join check.path, check.pc, ?_,
    check.memory.trans setup.memory, check.running.trans setup.running, ?_⟩⟩
  · intro r h12 h13
    exact (check.regs r h12 h13).trans (setup.regs r h12 h13)
  · rw [List.length_append]
    exact Nat.add_le_add setup.steps check.steps

/-- Native sent-packet capacity accepts both endpoints of the configured range. -/
theorem sentCheck {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 288)
    (readable : s.mem.canRead (configPtr s + 144) 8 = true) :
    let sent := (s.mem.read64 (configPtr s + 144)).toNat
    Nonempty (Guarded base s 312 (sent < 16 ∨ 2^16 < sent) 6) := by
  let sent := (s.mem.read64 (configPtr s + 144)).toNat
  obtain ⟨raw, rawValue⟩ := readImmediate (base := base) (s := s) 72 144 88 (by decide) (by decide) true 16
    code running pc readable (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have classify : badImmediate true 16#64 (s.mem.read64 (configPtr s + BitVec.ofNat 64 144)) ↔
      sent < 16 := Iff.rfl
  let first := raw.recheck classify
  change Nonempty (Guarded base s 312 (sent < 16 ∨ 2^16 < sent) (3 + 3))
  apply first.concat (secondLen := 3)
  intro enough
  let b := first.result
  let t := (b.writeReg64 (.gpr 13) 65536#64).advancePC
  have bPC : b.pc = base + 300 := by simpa only [if_neg enough] using first.pc
  have loaded : HasImage base b.mem := by rw [first.memory]; exact code
  have live := first.running.trans running
  have move : BeforeReturn (program base) b
      [observe b (.moveWide .W64 .MOVZ (.gpr 13) 1 16)] t :=
    BeforeReturn.atWord ⟨75, by decide⟩ loaded live bPC (by decide +kernel) (fun _ e => by cases e) rfl
  have tPC : t.pc = base + 304 := offsetNext base _ 75 bPC
  obtain ⟨p, _⟩ := cmpUpper (base := base) (s := t) 76 76 (by decide) (by decide) true
    (by exact loaded) (by exact live) tPC (by decide +kernel) (by decide +kernel)
  have tv : t.readReg64 (.gpr 12) = s.mem.read64 (configPtr s + 144) :=
    (regWriteOther b 13 12 _ (by decide)).trans rawValue
  have lim : t.readReg64 (.gpr 13) = 65536#64 := loadedWord b 13 _ (by decide)
  have bad : badUpper true (t.readReg64 (.gpr 13)) (t.readReg64 (.gpr 12)) ↔ 2^16 < sent := by
    rw [tv, lim]
    rfl
  let check := p.recheck bad
  refine ⟨⟨_, check.result, move.join check.path, check.pc, ?_, check.memory, check.running, ?_⟩⟩
  · intro r hr hs
    exact (check.regs r hr hs).trans (regWriteOther b 13 r _ hs)
  · exact Nat.succ_le_succ check.steps

private def wordView (s : State) (off : Nat) := (s.mem.read64 (configPtr s + BitVec.ofNat 64 off)).toNat

private theorem wordView_read (s : State) (off : Nat) :
    readWord (byteAt s (configPtr s)) off = wordView s off := readWord_at s (configPtr s) off

private def ValidationReads (s : State) : Prop :=
  ∀ off : Nat, off ≤ 184 → s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true

private theorem Guarded.transferReads {base : Address} {s : State} {site len : Nat} {bad : Prop}
    [Decidable bad] (g : Guarded base s site bad len) (r : ValidationReads s) :
    ValidationReads g.result := fun off h => g.reads off (r off h)

private theorem Guarded.sameView {base : Address} {s : State} {site len : Nat} {bad : Prop}
    [Decidable bad] (g : Guarded base s site bad len) (off : Nat) :
    wordView g.result off = wordView s off := congrArg BitVec.toNat (g.sameWord off)

private theorem Guarded.position {base : Address} {s : State} {site len : Nat} {bad : Prop}
    [Decidable bad] (g : Guarded base s site bad len) (pass : ¬bad) :
    g.result.pc = base + BitVec.ofNat 64 site := by rw [g.pc, if_neg pass]

private def invalidSent (read : Nat → Nat) : Prop :=
  (read 144 < 16 ∨ 2^16 < read 144)

private instance (read : Nat → Nat) : Decidable (invalidSent read) := by
  unfold invalidSent
  infer_instance

private theorem finishSent {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 288)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidSent (wordView s)) 6) := by
  obtain ⟨p⟩ := sentCheck code running pc (read 144 (by decide))
  have cond : (let sent := (s.mem.read64 (configPtr s + 144)).toNat; sent < 16 ∨ 2^16 < sent) ↔
      invalidSent (wordView s) := by
    rfl
  exact ⟨p.recheck cond⟩

private def invalidKeyUpdate (read : Nat → Nat) : Prop :=
  2^23 ≤ read 184 ∨
  invalidSent read

private instance (read : Nat → Nat) : Decidable (invalidKeyUpdate read) := by
  unfold invalidKeyUpdate
  infer_instance

private theorem finishKeyUpdate {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 272)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidKeyUpdate (wordView s)) 10) := by
  obtain ⟨raw⟩ := keyUpdateCheck code running pc (read 184 (by decide))
  have cond : (2^23 ≤ readWord (byteAt s (configPtr s)) 184) ↔
      (2^23 ≤ wordView s 184) := by rw [wordView_read]
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidKeyUpdate (wordView s)) (4 + 6))
  unfold invalidKeyUpdate
  apply p.concat (secondLen := 6)
  intro pass
  obtain ⟨q0⟩ := finishSent (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass)
    (p.transferReads read)
  have same : invalidSent (wordView p.result) ↔ invalidSent (wordView s) := by
    unfold invalidSent
    simp only [p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidFlags (read : Nat → Nat) : Prop :=
  1 < read 136 ∨
  invalidKeyUpdate read

private instance (read : Nat → Nat) : Decidable (invalidFlags read) := by
  unfold invalidFlags
  infer_instance

private theorem finishFlags {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 260)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidFlags (wordView s)) 13) := by
  obtain ⟨raw⟩ := flagCheck code running pc (read 136 (by decide))
  have cond : (1 < readWord (byteAt s (configPtr s)) 136) ↔
      (1 < wordView s 136) := by rw [wordView_read]
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidFlags (wordView s)) (3 + 10))
  unfold invalidFlags
  apply p.concat (secondLen := 10)
  intro pass
  obtain ⟨q0⟩ := finishKeyUpdate (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass)
    (p.transferReads read)
  have same : invalidKeyUpdate (wordView p.result) ↔ invalidKeyUpdate (wordView s) := by
    unfold invalidKeyUpdate invalidSent
    simp only [p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidQueue (read : Nat → Nat) : Prop :=
  read 128 = 0 ∨
  invalidFlags read

private instance (read : Nat → Nat) : Decidable (invalidQueue read) := by
  unfold invalidQueue
  infer_instance

private theorem finishQueue {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 252)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidQueue (wordView s)) 15) := by
  obtain ⟨raw⟩ := streamQueueCheck code running pc (read 128 (by decide))
  have cond : (readWord (byteAt s (configPtr s)) 128 = 0) ↔
      (wordView s 128 = 0) := by rw [wordView_read]
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidQueue (wordView s)) (2 + 13))
  unfold invalidQueue
  apply p.concat (secondLen := 13)
  intro pass
  obtain ⟨q0⟩ := finishFlags (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass)
    (p.transferReads read)
  have same : invalidFlags (wordView p.result) ↔ invalidFlags (wordView s) := by
    unfold invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidFlow (read : Nat → Nat) : Prop :=
  (2^60 ≤ read 104 ∨ (2^60 ≤ read 112 ∨ 2^60 ≤ read 120)) ∨
  invalidQueue read

private instance (read : Nat → Nat) : Decidable (invalidFlow read) := by
  unfold invalidFlow
  infer_instance

private theorem finishFlow {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 216)
    (flowLimit : s.readReg64 (.gpr 13) = 1152921504606846976#64)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidFlow (wordView s)) 24) := by
  obtain ⟨raw⟩ := flowBounds code running pc flowLimit (fun off member =>
    read off (by simp at member; omega))
  have cond : (badUpper false 1152921504606846976#64 (s.mem.read64 (configPtr s + BitVec.ofNat 64 104)) ∨
      (badUpper false 1152921504606846976#64 (s.mem.read64 (configPtr s + BitVec.ofNat 64 112)) ∨
        badUpper false 1152921504606846976#64 (s.mem.read64 (configPtr s + BitVec.ofNat 64 120)))) ↔
      (2^60 ≤ wordView s 104 ∨ (2^60 ≤ wordView s 112 ∨ 2^60 ≤ wordView s 120)) := by
    rfl
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidFlow (wordView s)) (9 + 15))
  unfold invalidFlow
  apply p.concat (secondLen := 15)
  intro pass
  obtain ⟨q0⟩ := finishQueue (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass)
    (p.transferReads read)
  have same : invalidQueue (wordView p.result) ↔ invalidQueue (wordView s) := by
    unfold invalidQueue invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 128, p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidSetupFlow (read : Nat → Nat) : Prop :=
  invalidFlow read

private instance (read : Nat → Nat) : Decidable (invalidSetupFlow read) := by
  unfold invalidSetupFlow
  infer_instance

private theorem finishSetupFlow {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 208)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidSetupFlow (wordView s)) 26) := by
  obtain ⟨p, limit⟩ := flowBoundSetup code running pc
  have pass : ¬False := by intro f; exact f
  obtain ⟨q0⟩ := finishFlow (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass) limit
    (p.transferReads read)
  have same : invalidFlow (wordView p.result) ↔ invalidFlow (wordView s) := by
    unfold invalidFlow invalidQueue invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 104, p.sameView 112, p.sameView 120, p.sameView 128, p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨(p.progress pass (q0.recheck same)).recheck (by simp only [false_or, invalidSetupFlow])⟩

private def invalidKeepAlive (read : Nat → Nat) : Prop :=
  2^40 ≤ read 96 ∨
  invalidSetupFlow read

private instance (read : Nat → Nat) : Decidable (invalidKeepAlive read) := by
  unfold invalidKeepAlive
  infer_instance

private theorem finishKeepAlive {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 196)
    (timerLimit : s.readReg64 (.gpr 13) = 1099511627776#64)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidKeepAlive (wordView s)) 29) := by
  obtain ⟨raw⟩ := keepAliveBound code running pc timerLimit (read 96 (by decide))
  have cond : (2^40 ≤ (s.mem.read64 (configPtr s + BitVec.ofNat 64 96)).toNat) ↔
      2^40 ≤ wordView s 96 := Iff.rfl
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidKeepAlive (wordView s)) (3 + 26))
  unfold invalidKeepAlive
  apply p.concat (secondLen := 26)
  intro pass
  obtain ⟨q0⟩ := finishSetupFlow (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass)
    (p.transferReads read)
  have same : invalidSetupFlow (wordView p.result) ↔ invalidSetupFlow (wordView s) := by
    unfold invalidSetupFlow invalidFlow invalidQueue invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 104, p.sameView 112, p.sameView 120, p.sameView 128, p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidHandshake (read : Nat → Nat) : Prop :=
  (read 88 = 0 ∨ 2^40 ≤ read 88) ∨
  invalidKeepAlive read

private instance (read : Nat → Nat) : Decidable (invalidHandshake read) := by
  unfold invalidHandshake
  infer_instance

private theorem finishHandshake {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 180)
    (timerLimit : s.readReg64 (.gpr 13) = 1099511627776#64)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidHandshake (wordView s)) 33) := by
  obtain ⟨raw, limit⟩ := handshakeBound code running pc timerLimit (read 88 (by decide))
  have cond : ((s.mem.read64 (configPtr s + 88)).toNat = 0 ∨
      2^40 ≤ (s.mem.read64 (configPtr s + 88)).toNat) ↔ (wordView s 88 = 0 ∨ 2^40 ≤ wordView s 88) := by
    rfl
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidHandshake (wordView s)) (4 + 29))
  unfold invalidHandshake
  apply p.concat (secondLen := 29)
  intro pass
  obtain ⟨q0⟩ := finishKeepAlive (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass) limit
    (p.transferReads read)
  have same : invalidKeepAlive (wordView p.result) ↔ invalidKeepAlive (wordView s) := by
    unfold invalidKeepAlive invalidSetupFlow invalidFlow invalidQueue invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 96, p.sameView 104, p.sameView 112, p.sameView 120, p.sameView 128, p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

private def invalidIdle (read : Nat → Nat) : Prop :=
  2^40 ≤ read 80 ∨
  invalidHandshake read

private instance (read : Nat → Nat) : Decidable (invalidIdle read) := by
  unfold invalidIdle
  infer_instance

private theorem finishIdle {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 152)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidIdle (wordView s)) 40) := by
  obtain ⟨raw, limit⟩ := idleBound code running pc (read 80 (by decide))
  have cond : (2^40 ≤ (s.mem.read64 (configPtr s + 80)).toNat) ↔
      2^40 ≤ wordView s 80 := Iff.rfl
  let p := raw.recheck cond
  change Nonempty (Guarded base s 312 (invalidIdle (wordView s)) (7 + 33))
  unfold invalidIdle
  apply p.concat (secondLen := 33)
  intro pass
  obtain ⟨q0⟩ := finishHandshake (base := base) (s := p.result)
    (by rw [p.memory]; exact code) (p.running.trans running) (p.position pass) limit
    (p.transferReads read)
  have same : invalidHandshake (wordView p.result) ↔ invalidHandshake (wordView s) := by
    unfold invalidHandshake invalidKeepAlive invalidSetupFlow invalidFlow invalidQueue invalidFlags invalidKeyUpdate invalidSent
    simp only [p.sameView 88, p.sameView 96, p.sameView 104, p.sameView 112, p.sameView 120, p.sameView 128, p.sameView 136, p.sameView 184, p.sameView 144]
  exact ⟨q0.recheck same⟩

/-- Starting at the first timer load, the linked checks continue to result
arithmetic exactly when all remaining configuration constraints pass. -/
theorem finishConfigValidation {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 152)
    (read : ValidationReads s) :
    Nonempty (Guarded base s 312 (invalidIdle (wordView s)) 40) :=
  finishIdle code running pc read

def validStateCounts (c : Config) : Prop :=
  (0 < c.connections ∧ c.connections < 2^16) ∧
  (0 < c.streams ∧ c.streams ≤ 2^20) ∧
  (2^16 ≤ c.heapBytes ∧ c.heapBytes ≤ 2^40 ∧ c.heapBytes &&& (c.heapBytes - 1) = 0)

def validLimits (c : Config) : Prop :=
  c.idle < 2^40 ∧ (0 < c.handshake ∧ c.handshake < 2^40) ∧ c.keepAlive < 2^40 ∧
  c.maxData < 2^60 ∧ c.streamData < 2^60 ∧ c.maxStreams < 2^60 ∧
  0 < c.streamQueue ∧ c.flags ≤ 1 ∧ (16 ≤ c.sent ∧ c.sent ≤ 2^16) ∧ c.keyUpdate < 2^23

instance (c : Config) : Decidable (validStateCounts c) := by unfold validStateCounts; infer_instance
instance (c : Config) : Decidable (validLimits c) := by unfold validLimits; infer_instance

theorem valid_parts (c : Config) :
    valid c ↔ configPrefix ≤ c.size ∧ c.version = 1 ∧
      (c.keyType = 1 ∨ c.keyType = 2) ∧ validStateCounts c ∧ validLimits c := by
  simp only [valid, validStateCounts, validLimits, and_assoc]

private theorem lateCorrespondence (s : State) :
    ¬invalidIdle (wordView s) ↔ validLimits (config (byteAt s (configPtr s))) := by
  simp only [invalidIdle, invalidHandshake, invalidKeepAlive, invalidSetupFlow, invalidFlow,
    invalidQueue, invalidFlags, invalidKeyUpdate, invalidSent, Bool.not_eq_true, not_or,
    Nat.not_le, Nat.not_lt, ← Nat.pos_iff_ne_zero, validLimits, config, wordView_read]
  simp only [and_assoc, and_comm, and_left_comm]

/-- The linked suffix applies the independent timer, flow and capacity rules
without changing the validated counts or heap value. -/
theorem lateValidation {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 152)
    (read : ∀ off : Nat, off ≤ 184 → s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true) :
    ∃ trace t, BeforeReturn (program base) s trace t ∧ t.mem = s.mem ∧ t.status = .Running ∧
      outputPtr t = outputPtr s ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      t.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) ∧
      t.readReg64 (.gpr 11) = s.readReg64 (.gpr 11) ∧
      (∀ r, r ≠ 12#5 → r ≠ 13#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = base + (if validLimits (config (byteAt s (configPtr s))) then 312 else 384) ∧ trace.length ≤ 40 := by
  obtain ⟨p⟩ := finishConfigValidation code running pc read
  refine ⟨p.trace, p.result, p.path, p.memory, p.running.trans running,
    p.regs 2 (by decide) (by decide), p.regs 9 (by decide) (by decide),
    p.regs 10 (by decide) (by decide), p.regs 11 (by decide) (by decide),
    p.regs, ?_, p.steps⟩
  rw [p.pc]
  by_cases good : validLimits (config (byteAt s (configPtr s)))
  · rw [if_pos good, if_neg ((lateCorrespondence s).mpr good)]
    rfl
  · rw [if_neg good, if_pos (Classical.byContradiction (fun h => good ((lateCorrespondence s).mp h)))]

end Quic.Layout.ARM64
