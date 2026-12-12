import Expected.QuicRangesAddARM64

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.CrxTouches.Registered (Chain Obs)

theorem words_decode : (words.map decode).all Option.isSome = true := by
  decide +kernel

/-- Every decoded instruction is a local scalar instruction or a return. -/
def ordinary : Instr → Bool
  | .ldr .. | .str .. | .addSubImm .. | .addSubShift .. | .bitfield ..
  | .logicalShift .. | .condSelect .. | .moveWide .. | .b .. | .bCond .. | .ret .. => true
  | _ => false

theorem all_ordinary : (words.map decode).all (fun i => i.any ordinary) = true := by
  decide +kernel

theorem fetch_at {base : Word} {m : Memory} (image : HasImage base m) (site : Fin words.length) :
    (program base).fetchMem m (base + BitVec.ofNat 64 (4 * site.val)) = decode words[site.val] := by
  obtain ⟨aligned, executable, word⟩ := image site
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word]; simp

theorem fetch_exists {base : Word} {m : Memory} (image : HasImage base m) (site : Fin words.length) :
    ∃ inst, (program base).fetchMem m (base + BitVec.ofNat 64 (4 * site.val)) = some inst := by
  rw [fetch_at image site]
  have mem : decode words[site.val] ∈ words.map decode :=
    List.mem_map.mpr ⟨words[site.val], List.getElem_mem site.isLt, rfl⟩
  have decoded := (List.all_eq_true.mp words_decode) _ mem
  cases inst : decode words[site.val] with
  | none => simp [inst] at decoded
  | some i => exact ⟨i, rfl⟩

theorem fetched_ordinary {base : Word} {m : Memory} {inst : Instr}
    (image : HasImage base m) (site : Fin words.length)
    (fetched : (program base).fetchMem m (base + BitVec.ofNat 64 (4 * site.val)) = some inst) :
    ordinary inst = true := by
  rw [fetch_at image site] at fetched
  have member : decode words[site.val] ∈ words.map decode :=
    List.mem_map.mpr ⟨words[site.val], List.getElem_mem site.isLt, rfl⟩
  have classified := List.all_eq_true.mp all_ordinary _ member
  rwa [fetched] at classified

theorem transition_deterministic {base cont : Word} {s t u : State}
    {left right : Quic.CrxTouches.Registered.Obs}
    (first : transition base cont s left t) (second : transition base cont s right u) :
    left = right ∧ t = u := by
  obtain ⟨_, _, i, fetchI, obsI, runI⟩ := first
  obtain ⟨_, _, j, fetchJ, obsJ, runJ⟩ := second
  have eq := Option.some.inj (fetchI.symm.trans fetchJ)
  subst j
  exact ⟨obsI.trans obsJ.symm, runI.trans runJ.symm⟩

private theorem at_step {base cont : Word} {s : State} {site : Fin words.length}
    {inst : Instr} (loaded : HasImage base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
    (running : s.status = .Running) (next : s.pc ≠ cont)
    (decodeAt : decode words[site.val] = some inst) :
    transition base cont s (observe inst s) ((program base).evalInst inst s) := by
  refine ⟨next, running, inst, ?_, rfl, rfl⟩
  rw [pc, fetch_at loaded site, decodeAt]

private def statusInstruction (status : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr 0) status 0

private def returnInstruction : Instr := .ret (.gpr 30)

theorem finish_at {base cont : Word} {s : State} {i j : Fin words.length} {status : BitVec 16}
    (move : decode words[i.val] = some (statusInstruction status))
    (returnSite : decode words[j.val] = some returnInstruction)
    (adjacent : j.val = i.val + 1)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (notHere : s.pc ≠ cont) (notNext : s.pc + 4 ≠ cont)
    (link : reg s 30 = cont) :
    ∃ t obs, Chain (transition base cont) s obs t ∧ obs.length = 2 ∧
      t.pc = cont ∧ reg t 0 = status.zeroExtend 64 ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.status = .Running ∧
      ∀ regIndex : BitVec 5, regIndex ≠ 0 → reg t regIndex = reg s regIndex := by
  let middle := (s.writeReg64 (.gpr 0) (status.zeroExtend 64)).advancePC
  let final := middle.setPC cont
  have middleEq : (program base).evalInst (statusInstruction status) s = middle := by
    simp [middle, Program.evalInst, execInstWithSvc, statusInstruction, State.writeReg]
  have finalEq : (program base).evalInst returnInstruction middle = final := by
    simp [final, returnInstruction, Program.evalInst, execInstWithSvc, middle, reg,
      State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write, ← link]
  have middlePC : middle.pc = base + BitVec.ofNat 64 (4 * j.val) := by
    change s.pc + 4 = _
    rw [pc, adjacent, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have stepOne := at_step image pc running notHere move
  rw [middleEq] at stepOne
  have stepTwo := at_step (s := middle) (by exact image) middlePC
    (by exact running) (by exact notNext) returnSite
  rw [finalEq] at stepTwo
  refine ⟨final, _, .next stepOne (.next stepTwo (.nil final)), rfl, rfl, ?_, rfl, rfl, running, ?_⟩
  · simp [final, middle, reg, State.setPC, State.advancePC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  · intro n hn
    have different : n ≠ 0#5 := hn
    simp [final, middle, reg, State.setPC, State.advancePC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, different]

def ExitAt (offset : Word) (status : Word) : Prop :=
  ∀ base cont s, HasImage base s.mem → s.status = .Running →
    s.pc = base + offset → s.pc ≠ cont → s.pc + 4 ≠ cont → reg s 30 = cont →
    ∃ t obs, Chain (transition base cont) s obs t ∧ obs.length = 2 ∧
      t.pc = cont ∧ reg t 0 = status ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.status = .Running ∧
      ∀ n : BitVec 5, n ≠ 0 → reg t n = reg s n

theorem exit_success : ExitAt 344 0 := by
  intro base cont s image running pc notHere notNext link
  exact finish_at (i := ⟨86, by decide⟩) (j := ⟨87, by decide⟩) (status := 0)
    (by decide +kernel) (by decide +kernel) rfl image running pc notHere notNext link

theorem exit_invalid : ExitAt 352 2 := by
  intro base cont s image running pc notHere notNext link
  exact finish_at (i := ⟨88, by decide⟩) (j := ⟨89, by decide⟩) (status := 2)
    (by decide +kernel) (by decide +kernel) rfl image running pc notHere notNext link

theorem exit_no_room : ExitAt 360 1 := by
  intro base cont s image running pc notHere notNext link
  exact finish_at (i := ⟨90, by decide⟩) (j := ⟨91, by decide⟩) (status := 1)
    (by decide +kernel) (by decide +kernel) rfl image running pc notHere notNext link

private def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem subtractCarry (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), BitVec.add_assoc, BitVec.add_comm a, BitVec.add_assoc]

private theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  have zero : (compareFlags a b).z = ((AddWithCarry64 a (~~~b) true).1 == 0) := rfl
  rw [zero, subtractCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private def loadCapacity : Instr := .ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 1) 16)
private def cmp4 : Instr := .addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false
private def cmp6 : Instr := .addSubImm .W64 .SUBS .xzr (.gpr 6) 6 false
private def branchFour : Instr := .bCond .EQ 12
private def branchInvalid : Instr := .bCond .NE 336

private theorem cmpCapacity (base : Word) (s : State) (value : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 6) value false) s =
      (s.setPState (compareFlags (reg s 6) (value.zeroExtend 64))).advancePC := rfl

/-- The malformed-capacity path retires only a request load and scalar
    operations before returning status two with the whole memory unchanged. -/
theorem unsupported_capacity_return (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (entry : s.pc = base) (link : reg s 30 = cont)
    (separate : ∀ offset ∈ ([0, 4, 8, 12, 16, 352, 356] : List Word), base + offset ≠ cont)
    (readable : s.mem.canRead (reg s 1 + 16) 8 = true)
    (notFour : s.mem.read64 (reg s 1 + 16) ≠ 4)
    (notSix : s.mem.read64 (reg s 1 + 16) ≠ 6) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 7 ∧
      t.pc = cont ∧ reg t 0 = 2 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running := by
  let cap := s.mem.read64 (reg s 1 + 16)
  let loaded := (s.writeReg64 (.gpr 6) cap).advancePC
  let checked4 := (loaded.setPState (compareFlags cap 4)).advancePC
  let skipped := checked4.advancePC
  let checked6 := (skipped.setPState (compareFlags cap 6)).advancePC
  let rejected := checked6.setPC (base + 352)
  have loadEq : (program base).evalInst loadCapacity s = loaded := by
    simp [loadCapacity, loaded, cap, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      reg] at readable ⊢
    simp [readable]
  have at1 : loaded.pc = base + 4 := by
    change s.pc + 4 = _
    rw [entry]
  have at2 : checked4.pc = base + 8 := by
    change loaded.pc + 4 = _
    rw [at1, BitVec.add_assoc]
    rfl
  have at3 : skipped.pc = base + 12 := by
    change checked4.pc + 4 = _
    rw [at2, BitVec.add_assoc]
    rfl
  have at4 : checked6.pc = base + 16 := by
    change skipped.pc + 4 = _
    rw [at3, BitVec.add_assoc]
    rfl
  have regLoad : reg loaded 6 = cap := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have regSkip : reg skipped 6 = cap := regLoad
  have skipEq : (program base).evalInst branchFour checked4 = skipped := by
    change (if (compareFlags cap 4).z then checked4.setPC (checked4.pc + 12)
      else checked4.advancePC) = _
    rw [compareZero]
    simp [show cap ≠ 4#64 from notFour, skipped]
  have rejectEq : (program base).evalInst branchInvalid checked6 = rejected := by
    change (if !(compareFlags cap 6).z then checked6.setPC (checked6.pc + 336)
      else checked6.advancePC) = _
    rw [compareZero, at4]
    simp [show cap ≠ 6#64 from notSix, rejected, BitVec.add_assoc]
  have step0 := at_step (site := ⟨0, by decide⟩) (inst := loadCapacity) image
    (by simpa using entry) running (by rw [entry]; exact (by simpa using separate 0 (by decide)))
    (by decide +kernel)
  rw [loadEq] at step0
  have step1 := at_step (site := ⟨1, by decide⟩) (inst := cmp4) (s := loaded) image
    at1 running (by rw [at1]; exact separate 4 (by decide)) (by decide +kernel)
  have compare4Eq : (program base).evalInst cmp4 loaded = checked4 := by
    rw [cmp4, cmpCapacity, regLoad]
    rfl
  rw [compare4Eq] at step1
  have step2 := at_step (site := ⟨2, by decide⟩) (inst := branchFour) (s := checked4) image
    at2 running (by rw [at2]; exact separate 8 (by decide)) (by decide +kernel)
  rw [skipEq] at step2
  have step3 := at_step (site := ⟨3, by decide⟩) (inst := cmp6) (s := skipped) image
    at3 running (by rw [at3]; exact separate 12 (by decide)) (by decide +kernel)
  have compare6Eq : (program base).evalInst cmp6 skipped = checked6 := by
    rw [cmp6, cmpCapacity, regSkip]
    rfl
  rw [compare6Eq] at step3
  have step4 := at_step (site := ⟨4, by decide⟩) (inst := branchInvalid) (s := checked6) image
    at4 running (by rw [at4]; exact separate 16 (by decide)) (by decide +kernel)
  rw [rejectEq] at step4
  have linkStill : reg rejected 30 = cont := by
    simpa [rejected, checked6, skipped, checked4, loaded, reg, State.advancePC, State.setPC,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using link
  obtain ⟨t, tail, after, length, pc, status, memory, stack, final, _⟩ := exit_invalid base cont rejected image
    running rfl (separate 352 (by decide))
    (by change base + 352 + 4 ≠ cont; rw [BitVec.add_assoc]; exact separate 356 (by decide))
    linkStill
  refine ⟨t, _, .next step0 (.next step1 (.next step2 (.next step3 (.next step4 after)))),
    ?_, pc, status, memory, stack, final⟩
  simp [length]

end Quic.RangesAdd.ARM64
