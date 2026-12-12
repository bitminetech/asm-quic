import Proofs.QuicRangesAddARM64Admission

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

/-- The instruction fetch lies at a concrete four-byte site of the linked leaf. -/
def locatedTransition (base continuation : Word) (s : State) (o : Obs) (t : State) : Prop :=
  transition base continuation s o t ∧ (∃ offset : Nat,
    offset + 4 ≤ image.length ∧ o.fetch = ⟨.fetch, base + BitVec.ofNat 64 offset, 4⟩) ∧
    (∀ inst, (program base).fetchMem s.mem s.pc = some inst → ordinary inst = true) ∧
    ∃ site : Fin words.length, s.pc = base + BitVec.ofNat 64 (4 * site.val) ∧
      decode words[site.val] = (program base).fetchMem s.mem s.pc

/-- Path refinements carry fetched code locations without changing the registered machine. -/
def LocatedRuns (os : OS) (load : Quic.Put24.Contract.Load os.profile) (s : State)
    (trace : List Obs) (t : State) : Prop :=
  Chain (locatedTransition load.actualEntry (layout load s).continuation) s trace t

theorem erase_locations {base cont : Word} {s t : State} {trace : List Obs}
    (run : Chain (locatedTransition base cont) s trace t) : Chain (transition base cont) s trace t := by
  induction run with
  | nil => exact .nil _
  | next head _ ih => exact .next head.1 ih

theorem located_runs {os : OS} {load : Quic.Put24.Contract.Load os.profile} {s t : State}
    {trace : List Obs} (run : LocatedRuns os load s trace t) : Runs (registered os) load s trace t :=
  erase_locations run

private theorem at_step {base cont : Word} {s : State} {site : Fin words.length}
    {inst : Instr} (loaded : HasImage base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
    (running : s.status = .Running) (next : s.pc ≠ cont)
    (decodeAt : decode words[site.val] = some inst) :
    locatedTransition base cont s (observe inst s) ((program base).evalInst inst s) := by
  refine ⟨⟨next, running, inst, ?_, rfl, rfl⟩, ⟨4 * site.val, ?_, ?_⟩, ?_, ?_⟩
  · rw [pc, fetch_at loaded site, decodeAt]
  · have count : words.length = 92 := by decide +kernel
    have length : image.length = 368 := by decide +kernel
    have within : site.val < 92 := Nat.lt_of_lt_of_le site.isLt (Nat.le_of_eq count)
    omega
  · change (⟨.fetch, s.pc, 4⟩ : Quic.Put24.Contract.Event) = _
    rw [pc]
  · intro i fetched
    rw [pc] at fetched
    exact fetched_ordinary loaded site fetched
  · exact ⟨site, pc, by rw [pc, fetch_at loaded site]⟩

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
    ∃ t obs, Chain (locatedTransition base cont) s obs t ∧ obs.length = 2 ∧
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
    ∃ t obs, Chain (locatedTransition base cont) s obs t ∧ obs.length = 2 ∧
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
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 7 ∧
      t.pc = cont ∧ reg t 0 = 2 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 6#5 < r → reg t r = reg s r) := by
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
  obtain ⟨t, tail, after, length, pc, status, memory, stack, final, untouched⟩ := exit_invalid base cont rejected image
    running rfl (separate 352 (by decide))
    (by change base + 352 + 4 ≠ cont; rw [BitVec.add_assoc]; exact separate 356 (by decide))
    linkStill
  refine ⟨t, _, .next step0 (.next step1 (.next step2 (.next step3 (.next step4 after)))),
    ?_, pc, status, memory, stack, final, ?_⟩
  · simp [length]
  · intro r hi
    have h6 : r ≠ 6#5 := by bv_omega
    rw [untouched r (by bv_omega)]
    simp [rejected, checked6, skipped, checked4, loaded, reg, State.advancePC, State.setPC,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h6]

private theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

private def compare (a b : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

private def scanEnd : Instr := .bCond .EQ 100
private def scanEndWord : Instr := .ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 4) 8)
private def scanFound : Instr := .bCond .CS 12
private def scanIncrement : Instr := .addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 16 false
private def scanLoop : Instr := .b (-24)

set_option maxHeartbeats 1000000 in
private theorem compareRegs (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (compare a b) s =
      (s.setPState (compareFlags (reg s a) (reg s b))).advancePC := by
  simp [compare, Program.evalInst, execInstWithSvc, evalAddSub,
    State.readReg, State.writeReg, compareFlags, reg, shiftVal, shift64, State.writeReg64]

set_option maxHeartbeats 1000000 in
private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem chain_append {base cont : Word} {a b c : State} {front back : List Obs}
    (first : Chain (locatedTransition base cont) a front b)
    (second : Chain (locatedTransition base cont) b back c) :
    Chain (locatedTransition base cont) a (front ++ back) c := by
  induction first with
  | nil => exact second
  | next step rest ih => exact .next step (ih second)

private theorem scan_read (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56)
    (separate : ∀ offset ∈ ([56, 60, 64, 68] : List Word), base + offset ≠ cont)
    (inList : reg s 4 ≠ reg s 5)
    (readable : s.mem.canRead (reg s 4 + 8) 8 = true) :
    let endpoint := s.mem.read64 (reg s 4 + 8)
    let checked := (s.setPState (compareFlags (reg s 4) (reg s 5))).advancePC
    let room := checked.advancePC
    let loaded := (room.writeReg64 (.gpr 8) endpoint).advancePC
    let compared := (loaded.setPState (compareFlags endpoint (reg s 1))).advancePC
    compared.pc = base + 72 ∧
      Chain (locatedTransition base cont) s
        [observe (compare 4 5) s, observe scanEnd checked, observe scanEndWord room,
          observe (compare 8 1) loaded] compared := by
  let checked := (s.setPState (compareFlags (reg s 4) (reg s 5))).advancePC
  let room := checked.advancePC
  let endpoint := s.mem.read64 (reg s 4 + 8)
  let loaded := (room.writeReg64 (.gpr 8) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 1))).advancePC
  have at15 : checked.pc = base + 60 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at16 : room.pc = base + 64 := by
    change checked.pc + 4 = _
    rw [at15, BitVec.add_assoc]
    rfl
  have at17 : loaded.pc = base + 68 := by
    change room.pc + 4 = _
    rw [at16, BitVec.add_assoc]
    rfl
  have at18 : compared.pc = base + 72 := by
    change loaded.pc + 4 = _
    rw [at17, BitVec.add_assoc]
    rfl
  have endEq : (program base).evalInst scanEnd checked = room := by
    change (if (compareFlags (reg s 4) (reg s 5)).z then checked.setPC (checked.pc + 100)
      else checked.advancePC) = _
    rw [compareZero]
    have h : reg s 4#5 ≠ reg s 5#5 := inList
    simp [h, room]
  have loadEq : (program base).evalInst scanEndWord room = loaded := by
    have allowed : room.mem.canRead (room.readReg64 (.gpr 4#5) + 8#64) 8 = true := readable
    simp [scanEndWord, loaded, endpoint, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      reg, allowed]
    rfl
  have value8 : reg loaded 8 = endpoint := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have value1 : reg loaded 1 = reg s 1 := by
    simp [loaded, room, checked, reg, State.advancePC, State.readReg64, State.writeReg64,
      State.setPState, RegFile.read, RegFile.write]
  have compareEq : (program base).evalInst (compare 8 1) loaded = compared := by
    rw [compareRegs, value8, value1]
  have step14 := at_step (site := ⟨14, by decide⟩) (inst := compare 4 5) image
    pc running (by rw [pc]; exact separate 56 (by decide)) (by decide +kernel)
  rw [compareRegs] at step14
  have step15 := at_step (site := ⟨15, by decide⟩) (inst := scanEnd) (s := checked) image
    at15 running (by rw [at15]; exact separate 60 (by decide)) (by decide +kernel)
  rw [endEq] at step15
  have step16 := at_step (site := ⟨16, by decide⟩) (inst := scanEndWord) (s := room) image
    at16 running (by rw [at16]; exact separate 64 (by decide)) (by decide +kernel)
  rw [loadEq] at step16
  have step17 := at_step (site := ⟨17, by decide⟩) (inst := compare 8 1) (s := loaded) image
    at17 running (by rw [at17]; exact separate 68 (by decide)) (by decide +kernel)
  rw [compareEq] at step17
  exact ⟨at18, .next step14 (.next step15 (.next step16 (.next step17 (.nil compared))))⟩

/-- One scan iteration skips an entry whose right endpoint is strictly
    before the incoming start. It consumes one endpoint read. -/
theorem scan_skip (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56)
    (separate : ∀ offset ∈ ([56, 60, 64, 68, 72, 76, 80] : List Word), base + offset ≠ cont)
    (inList : reg s 4 ≠ reg s 5)
    (readable : s.mem.canRead (reg s 4 + 8) 8 = true)
    (before : s.mem.read64 (reg s 4 + 8) < reg s 1) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 7 ∧
      t.pc = s.pc ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 4 = reg s 4 + 16 ∧
      (∀ n : BitVec 5, n ≠ 4#5 → n ≠ 8#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [⟨.read, reg s 4 + 8, 8⟩] := by
  let checked := (s.setPState (compareFlags (reg s 4) (reg s 5))).advancePC
  let room := checked.advancePC
  let endpoint := s.mem.read64 (reg s 4 + 8)
  let loaded := (room.writeReg64 (.gpr 8) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 1))).advancePC
  let skipped := compared.advancePC
  let next := (skipped.writeReg64 (.gpr 4) (reg s 4 + 16)).advancePC
  let final := next.setPC (base + 56)
  have hseparate : ∀ offset ∈ ([56, 60, 64, 68] : List Word), base + offset ≠ cont := by
    intro offset member
    apply separate
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member ⊢
    rcases member with h | h | h | h <;> simp [h]
  have hprefix := scan_read base cont s image running pc hseparate inList readable
  change compared.pc = base + 72 ∧
    Chain (locatedTransition base cont) s
      [observe (compare 4 5) s, observe scanEnd checked, observe scanEndWord room,
        observe (compare 8 1) loaded] compared at hprefix
  obtain ⟨at18, headSteps⟩ := hprefix
  have at19 : skipped.pc = base + 76 := by
    change compared.pc + 4 = _
    rw [at18, BitVec.add_assoc]
    rfl
  have at20 : next.pc = base + 80 := by
    change skipped.pc + 4 = _
    rw [at19, BitVec.add_assoc]
    rfl
  have skipEq : (program base).evalInst scanFound compared = skipped := by
    change (if (compareFlags endpoint (reg s 1)).c then compared.setPC (compared.pc + 12)
      else compared.advancePC) = _
    rw [compareCarry]
    have no : ¬ (reg s 1#5).toNat ≤ endpoint.toNat := Nat.not_le_of_gt before
    simp [no, skipped]
  have value4 : reg skipped 4 = reg s 4 := by
    simp [skipped, compared, loaded, room, checked, reg, State.advancePC, State.readReg64,
      State.writeReg64, State.setPState, RegFile.read, RegFile.write]
  have incrementEq : (program base).evalInst scanIncrement skipped = next := by
    simp [scanIncrement, next, Program.evalInst, execInstWithSvc, evalAddSub,
      State.readReg, State.writeReg, addCarry, reg]
    change (skipped.writeReg64 _ (reg skipped 4 + 16)).advancePC = _
    exact congrArg (fun value => (skipped.writeReg64 (.gpr 4) (value + 16)).advancePC) value4
  have branchEq : (program base).evalInst scanLoop next = final := by
    change next.setPC (next.pc + (-24#64)) = _
    rw [at20]
    simp [final, BitVec.add_assoc]
  have step18 := at_step (site := ⟨18, by decide⟩) (inst := scanFound) (s := compared) image
    at18 running (by rw [at18]; exact separate 72 (by decide)) (by decide +kernel)
  rw [skipEq] at step18
  have step19 := at_step (site := ⟨19, by decide⟩) (inst := scanIncrement) (s := skipped) image
    at19 running (by rw [at19]; exact separate 76 (by decide)) (by decide +kernel)
  rw [incrementEq] at step19
  have step20 := at_step (site := ⟨20, by decide⟩) (inst := scanLoop) (s := next) image
    at20 running (by rw [at20]; exact separate 80 (by decide)) (by decide +kernel)
  rw [branchEq] at step20
  have tailSteps : Chain (locatedTransition base cont) compared
      [observe scanFound compared, observe scanIncrement skipped, observe scanLoop next] final :=
    .next step18 (.next step19 (.next step20 (.nil final)))
  refine ⟨final, _, chain_append headSteps tailSteps, rfl, pc.symm, rfl, rfl, running, ?_, ?_, rfl⟩
  · simp [final, next, skipped, compared, loaded, room, checked, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write]
  · intro n h4 h8
    simp [final, next, skipped, compared, loaded, room, checked, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, h4, h8]

def prefixPointer : Nat → Word → Word
  | 0, start => start
  | n + 1, start => prefixPointer n (start + 16)

theorem prefixPointer_add (n : Nat) (start : Word) :
    prefixPointer n start = start + BitVec.ofNat 64 (16 * n) := by
  induction n generalizing start with
  | zero => simp [prefixPointer]
  | succ n ih =>
    rw [prefixPointer, ih, BitVec.add_assoc]
    change start + (BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * n)) = _
    rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (16 * n)]

/-- Every earlier entry advances the fetched prefix scan by one slot. -/
theorem scan_skip_prefix (base cont : Word) (n : Nat) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56)
    (separate : ∀ offset ∈ ([56, 60, 64, 68, 72, 76, 80] : List Word), base + offset ≠ cont)
    (earlier : ∀ i < n, let ptr := prefixPointer i (reg s 4)
      ptr ≠ reg s 5 ∧ s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.read64 (ptr + 8) < reg s 1) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 7 * n ∧
      t.pc = s.pc ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 4 = reg s 4 + BitVec.ofNat 64 (16 * n) ∧
      (∀ r : BitVec 5, r ≠ 4#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      trace.flatMap (·.data) =
        (List.range n).map (fun i => ⟨.read, prefixPointer i (reg s 4) + 8, 8⟩) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], .nil s, rfl, rfl, rfl, rfl, running, ?_, fun _ _ _ => rfl, rfl⟩
    simp
  | succ n ih =>
    obtain ⟨inList, readable, before⟩ := earlier 0 (Nat.zero_lt_succ n)
    obtain ⟨step, observations, taken, length, atScan, memory, sp, runningStep, ptr, untouched, data⟩ :=
      scan_skip base cont s image running pc separate inList readable before
    have upper : reg step 5 = reg s 5 := untouched 5 (by decide) (by decide)
    have incoming : reg step 1 = reg s 1 := untouched 1 (by decide) (by decide)
    have nextEarlier (i : Nat) (hi : i < n) :
        let p := prefixPointer i (reg step 4)
        p ≠ reg step 5 ∧ step.mem.canRead (p + 8) 8 = true ∧
          step.mem.read64 (p + 8) < reg step 1 := by
      rw [ptr, upper, incoming, memory]
      exact earlier (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨last, tail, steps, lengthTail, atScanTail, memoryTail, spTail, runningTail, ptrTail,
      untouchedTail, dataTail⟩ :=
      ih step (memory.symm ▸ image) runningStep (atScan.trans pc) nextEarlier
    refine ⟨last, observations ++ tail, chain_append taken steps, ?_, atScanTail.trans atScan,
      memoryTail.trans memory, spTail.trans sp, runningTail, ?_,
      fun r h4 h8 => (untouchedTail r h4 h8).trans (untouched r h4 h8), ?_⟩
    · simp [length, lengthTail, Nat.mul_succ, Nat.add_comm]
    · rw [ptrTail, ptr]
      rw [← prefixPointer_add n (reg s 4 + 16), ← prefixPointer_add (n + 1) (reg s 4)]
      rfl
    · rw [List.flatMap_append, data, dataTail, ptr, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl

/-- A non-earlier interval ends the prefix scan at the candidate overlap test. -/
theorem scan_candidate (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56)
    (separate : ∀ offset ∈ ([56, 60, 64, 68, 72] : List Word), base + offset ≠ cont)
    (inList : reg s 4 ≠ reg s 5)
    (readable : s.mem.canRead (reg s 4 + 8) 8 = true)
    (overlaps : (reg s 1).toNat ≤ (s.mem.read64 (reg s 4 + 8)).toNat) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 5 ∧
      t.pc = base + 84 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ n : BitVec 5, n ≠ 8#5 → reg t n = reg s n) ∧
      reg t 8 = s.mem.read64 (reg s 4 + 8) ∧
      trace.flatMap (·.data) = [⟨.read, reg s 4 + 8, 8⟩] := by
  let endpoint := s.mem.read64 (reg s 4 + 8)
  let checked := (s.setPState (compareFlags (reg s 4) (reg s 5))).advancePC
  let room := checked.advancePC
  let loaded := (room.writeReg64 (.gpr 8) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 1))).advancePC
  let final := compared.setPC (base + 84)
  have hseparate : ∀ offset ∈ ([56, 60, 64, 68] : List Word), base + offset ≠ cont := by
    intro offset member
    apply separate
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member ⊢
    rcases member with h | h | h | h <;> simp [h]
  have hprefix := scan_read base cont s image running pc hseparate inList readable
  change compared.pc = base + 72 ∧
    Chain (locatedTransition base cont) s
      [observe (compare 4 5) s, observe scanEnd checked, observe scanEndWord room,
        observe (compare 8 1) loaded] compared at hprefix
  obtain ⟨at18, headSteps⟩ := hprefix
  have branchEq : (program base).evalInst scanFound compared = final := by
    change (if (compareFlags endpoint (reg s 1)).c then compared.setPC (compared.pc + 12)
      else compared.advancePC) = _
    rw [compareCarry, at18]
    have h : (reg s 1#5).toNat ≤ endpoint.toNat := overlaps
    simp [h, final, BitVec.add_assoc]
  have step18 := at_step (site := ⟨18, by decide⟩) (inst := scanFound) (s := compared) image
    at18 running (by rw [at18]; exact separate 72 (by decide)) (by decide +kernel)
  rw [branchEq] at step18
  refine ⟨final, _, chain_append headSteps (.next step18 (.nil final)), rfl, rfl, rfl, rfl, running, ?_, ?_, rfl⟩
  · intro n h8
    simp [final, compared, loaded, room, checked, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, h8]
  · simp [endpoint, final, compared, loaded, room, checked, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write]

/-- A prefix scan at its upper pointer takes the append branch without a load. -/
theorem scan_exhausted (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56) (notCompare : base + 56 ≠ cont) (notBranch : base + 60 ≠ cont)
    (pastLast : reg s 4 = reg s 5) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 2 ∧
      t.pc = base + 160 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ n, reg t n = reg s n) ∧ (trace.flatMap (·.data) = []) := by
  let checked := (s.setPState (compareFlags (reg s 4) (reg s 5))).advancePC
  let final := checked.setPC (base + 160)
  have at15 : checked.pc = base + 60 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branchEq : (program base).evalInst scanEnd checked = final := by
    change (if (compareFlags (reg s 4) (reg s 5)).z then checked.setPC (checked.pc + 100)
      else checked.advancePC) = _
    rw [compareZero, pastLast, at15]
    simp [final, BitVec.add_assoc]
  have step14 := at_step (site := ⟨14, by decide⟩) (inst := compare 4 5) image
    pc running (by simpa [pc] using notCompare) (by decide +kernel)
  rw [compareRegs] at step14
  have step15 := at_step (site := ⟨15, by decide⟩) (inst := scanEnd) (s := checked) image
    at15 running (by simpa [at15] using notBranch) (by decide +kernel)
  rw [branchEq] at step15
  exact ⟨final, _, .next step14 (.next step15 (.nil final)), rfl, rfl, rfl, rfl, running,
    fun _ => rfl, rfl⟩

private def candidateStart : Instr := .ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 4) 0)
private def candidateDisjoint : Instr := .bCond .HI 68

/-- The overlap test reads only the candidate start and compares it unsigned. -/
theorem test_candidate (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 84)
    (separate : ∀ offset ∈ ([84, 88, 92] : List Word), base + offset ≠ cont)
    (readable : s.mem.canRead (reg s 4) 8 = true) :
    let endpoint := s.mem.read64 (reg s 4)
    let dest := if reg s 2#5 < endpoint then base + 160 else base + 96
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 3 ∧
      t.pc = dest ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ n : BitVec 5, n ≠ 7#5 → reg t n = reg s n) ∧ reg t 7 = endpoint ∧
      trace.flatMap (·.data) = [⟨.read, reg s 4, 8⟩] := by
  let endpoint := s.mem.read64 (reg s 4)
  let loaded := (s.writeReg64 (.gpr 7) endpoint).advancePC
  let checked := (loaded.setPState (compareFlags endpoint (reg s 2#5))).advancePC
  let dest := if reg s 2#5 < endpoint then base + 160 else base + 96
  let final := checked.setPC dest
  have at22 : loaded.pc = base + 88 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at23 : checked.pc = base + 92 := by
    change loaded.pc + 4 = _
    rw [at22, BitVec.add_assoc]
    rfl
  have loadEq : (program base).evalInst candidateStart s = loaded := by
    have allowed : s.mem.canRead (s.readReg64 (.gpr 4#5)) 8 = true := readable
    simp [candidateStart, loaded, endpoint, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      reg, allowed]
  have value7 : reg loaded 7 = endpoint := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have value2 : reg loaded 2 = reg s 2#5 := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have cmpEq : (program base).evalInst (compare 7 2) loaded = checked := by
    rw [compareRegs, value7, value2]
  have hi : ((compareFlags endpoint (reg s 2#5)).c && !(compareFlags endpoint (reg s 2#5)).z) =
      decide (reg s 2#5 < endpoint) := by
    rw [compareCarry, compareZero]
    by_cases h : endpoint = reg s 2#5
    · simp [h]
    · have ne : endpoint.toNat ≠ (reg s 2#5).toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
      have iff : (reg s 2#5).toNat ≤ endpoint.toNat ↔ reg s 2#5 < endpoint := by
        change (reg s 2#5).toNat ≤ endpoint.toNat ↔ (reg s 2#5).toNat < endpoint.toNat
        omega
      simp [h, iff]
  have branchEq : (program base).evalInst candidateDisjoint checked = final := by
    change (if (compareFlags endpoint (reg s 2#5)).c && !(compareFlags endpoint (reg s 2#5)).z
      then checked.setPC (checked.pc + 68) else checked.advancePC) = _
    rw [hi]
    by_cases h : reg s 2#5 < endpoint
    · simp [h, final, dest, at23, BitVec.add_assoc]
    · simp [h, final, dest, State.advancePC, State.setPC, at23, BitVec.add_assoc]
  have step21 := at_step (site := ⟨21, by decide⟩) (inst := candidateStart) image
    pc running (by rw [pc]; exact separate 84 (by decide)) (by decide +kernel)
  rw [loadEq] at step21
  have step22 := at_step (site := ⟨22, by decide⟩) (inst := compare 7 2) (s := loaded) image
    at22 running (by rw [at22]; exact separate 88 (by decide)) (by decide +kernel)
  rw [cmpEq] at step22
  have step23 := at_step (site := ⟨23, by decide⟩) (inst := candidateDisjoint) (s := checked) image
    at23 running (by rw [at23]; exact separate 92 (by decide)) (by decide +kernel)
  rw [branchEq] at step23
  refine ⟨final, _, .next step21 (.next step22 (.next step23 (.nil final))),
    rfl, rfl, rfl, rfl, running, ?_, ?_, ?_⟩
  · intro n h7
    simp [final, checked, loaded, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      State.setPState, RegFile.read, RegFile.write, h7]
  · simp [endpoint, final, checked, loaded, reg, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, State.setPState, RegFile.read, RegFile.write]

  · simp [observe, candidateStart, candidateDisjoint, compare, evalAddrMode, reg]

private def branchFull : Instr := .bCond .EQ 44
private def branchFullAck : Instr := .bCond .NE 148

set_option maxHeartbeats 1500000 in
/-- The disjoint full-capacity ACK path returns with the input memory intact. -/
theorem reject_full_ack (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 160)
    (separate : ∀ offset ∈ ([160, 164, 208, 212, 360, 364] : List Word), base + offset ≠ cont)
    (full : reg s 3 = reg s 6) (ack : reg s 6 = 6) (link : reg s 30 = cont) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 6 ∧
      t.pc = cont ∧ reg t 0 = 1 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ n : BitVec 5, n ≠ 0 → reg t n = reg s n := by
  let checked := (s.setPState (compareFlags (reg s 3) (reg s 6))).advancePC
  let fullState := checked.setPC (base + 208)
  let checkedCap := (fullState.setPState (compareFlags (reg s 6) 4)).advancePC
  let rejected := checkedCap.setPC (base + 360)
  have at41 : checked.pc = base + 164 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at53 : checkedCap.pc = base + 212 := by
    change base + 208 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have fullEq : (program base).evalInst branchFull checked = fullState := by
    change (if (compareFlags (reg s 3) (reg s 6)).z then checked.setPC (checked.pc + 44)
      else checked.advancePC) = _
    rw [compareZero, full, at41]
    simp [fullState, BitVec.add_assoc]
  have rejectEq : (program base).evalInst branchFullAck checkedCap = rejected := by
    change (if !(compareFlags (reg s 6) 4).z then checkedCap.setPC (checkedCap.pc + 148)
      else checkedCap.advancePC) = _
    rw [compareZero, ack, at53]
    simp [rejected, BitVec.add_assoc]
  have step40 := at_step (site := ⟨40, by decide⟩) (inst := compare 3 6) image
    pc running (by rw [pc]; exact separate 160 (by decide)) (by decide +kernel)
  rw [compareRegs] at step40
  have step41 := at_step (site := ⟨41, by decide⟩) (inst := branchFull) (s := checked) image
    at41 running (by rw [at41]; exact separate 164 (by decide)) (by decide +kernel)
  rw [fullEq] at step41
  have step52 := at_step (site := ⟨52, by decide⟩) (inst := cmp4) (s := fullState) image
    rfl running (separate 208 (by decide)) (by decide +kernel)
  change locatedTransition base cont fullState (observe cmp4 fullState)
    ((program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) fullState) at step52
  rw [cmpCapacity] at step52
  have step53 := at_step (site := ⟨53, by decide⟩) (inst := branchFullAck) (s := checkedCap) image
    at53 running (by rw [at53]; exact separate 212 (by decide)) (by decide +kernel)
  rw [rejectEq] at step53
  obtain ⟨final, tail, rest, count, finish, status, memory, sp, live, regs⟩ :=
    exit_no_room base cont rejected image running rfl (separate 360 (by decide))
      (by change base + 360 + 4 ≠ cont; rw [BitVec.add_assoc]; exact separate 364 (by decide))
      link
  have first : Chain (locatedTransition base cont) s
      [observe (compare 3 6) s, observe branchFull checked, observe cmp4 fullState,
        observe branchFullAck checkedCap] rejected :=
    .next step40 (.next step41 (.next step52 (.next step53 (.nil rejected))))
  refine ⟨final, _, chain_append first rest, ?_, finish, status, memory, sp, live, regs⟩
  simp [count]

private def storeStart : Instr := .str .X64 (.gpr 1) (.Offset (.gpr 4) 0)
private def storeStop : Instr := .str .X64 (.gpr 2) (.Offset (.gpr 4) 8)
private def storeCount : Instr := .str .B8 (.gpr 3) (.Offset (.gpr 0) 0)

set_option maxHeartbeats 2000000 in
/-- The success epilogue writes the selected interval, then publishes the count. -/
theorem finalize_success (base cont : Word) (s : State)
    (running : s.status = .Running) (pc : s.pc = base + 332)
    (separate : ∀ offset ∈ ([332, 336, 340, 344, 348] : List Word), base + offset ≠ cont)
    (link : reg s 30 = cont)
    (image : HasImage base s.mem)
    (startWrite : s.mem.canWrite (reg s 4) 8 = true)
    (stopWrite : s.mem.canWrite (reg s 4 + 8) 8 = true)
    (countWrite : s.mem.canWrite (reg s 0) 1 = true)
    (startApart : CodeApart base (reg s 4) 8)
    (stopApart : CodeApart base (reg s 4 + 8) 8)
    (countApart : CodeApart base (reg s 0) 1) :
    let result := (((s.mem.write64 (reg s 4) (reg s 1)).write64 (reg s 4 + 8) (reg s 2)).write8
      (reg s 0) ((reg s 3).extractLsb' 0 8))
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 5 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.mem = result ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ n : BitVec 5, n ≠ 0 → reg t n = reg s n := by
  let started := (s.setMem (s.mem.write64 (reg s 4) (reg s 1))).advancePC
  let stopped := (started.setMem (started.mem.write64 (reg s 4 + 8) (reg s 2))).advancePC
  let counted := (stopped.setMem (stopped.mem.write8 (reg s 0) ((reg s 3).extractLsb' 0 8))).advancePC
  have startImage : HasImage base started.mem := image_write64 image startApart (reg s 1)
  have stopImage : HasImage base stopped.mem := image_write64 startImage stopApart (reg s 2)
  have finalImage : HasImage base counted.mem := image_write8 stopImage countApart ((reg s 3).extractLsb' 0 8)
  have at84 : started.pc = base + 336 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at85 : stopped.pc = base + 340 := by
    change started.pc + 4 = _
    rw [at84, BitVec.add_assoc]
    rfl
  have at86 : counted.pc = base + 344 := by
    change stopped.pc + 4 = _
    rw [at85, BitVec.add_assoc]
    rfl
  have startEq : (program base).evalInst storeStart s = started := by
    have allowed : s.mem.canWrite (s.readReg64 (.gpr 4#5)) 8 = true := startWrite
    simp [storeStart, started, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, reg, allowed]
  have stopEq : (program base).evalInst storeStop started = stopped := by
    have allowed : started.mem.canWrite (started.readReg64 (.gpr 4#5) + 8#64) 8 = true := by
      change (s.mem.write64 (reg s 4) (reg s 1)).canWrite (reg s 4 + 8) 8 = true
      simpa only [writable_write64] using stopWrite
    simp [storeStop, stopped, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]
    rfl
  have countEq : (program base).evalInst storeCount stopped = counted := by
    have allowed : stopped.mem.canWrite (stopped.readReg64 (.gpr 0#5)) 1 = true := by
      change ((s.mem.write64 (reg s 4) (reg s 1)).write64 (reg s 4 + 8) (reg s 2)).canWrite (reg s 0) 1 = true
      simpa only [writable_write64] using countWrite
    simp [storeCount, counted, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]
    rfl
  have step83 := at_step (site := ⟨83, by decide⟩) (inst := storeStart) image
    pc running (by rw [pc]; exact separate 332 (by decide)) (by decide +kernel)
  rw [startEq] at step83
  have step84 := at_step (site := ⟨84, by decide⟩) (inst := storeStop) (s := started) startImage
    at84 running (by rw [at84]; exact separate 336 (by decide)) (by decide +kernel)
  rw [stopEq] at step84
  have step85 := at_step (site := ⟨85, by decide⟩) (inst := storeCount) (s := stopped) stopImage
    at85 running (by rw [at85]; exact separate 340 (by decide)) (by decide +kernel)
  rw [countEq] at step85
  obtain ⟨final, tail, rest, length, finish, status, memory, sp, live, regs⟩ :=
    exit_success base cont counted finalImage running at86
      (by rw [at86]; exact separate 344 (by decide))
      (by rw [at86, BitVec.add_assoc]; exact separate 348 (by decide)) link
  refine ⟨final, _, .next step83 (.next step84 (.next step85 rest)), ?_,
    finish, status, memory, sp, live, regs⟩
  simp [length]

set_option maxHeartbeats 2000000 in
/-- The final stores borrow one list region and leave every exterior byte intact. -/
theorem finalize_in_loan (base cont : Word) (s : State) (loan : Region) (offset : Nat)
    (running : s.status = .Running) (pc : s.pc = base + 332)
    (separate : ∀ site ∈ ([332, 336, 340, 344, 348] : List Word), base + site ≠ cont)
    (link : reg s 30 = cont)
    (image : HasImage base s.mem)
    (loanValid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (writable : regionAllows s.mem.canWrite loan)
    (offsetPos : 0 < offset) (offsetFits : offset + 16 ≤ loan.size)
    (header : reg s 0 = loan.base) (slot : reg s 4 = loan.base + BitVec.ofNat 64 offset) :
    let start := loan.base.toNat + offset
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 5 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ n : BitVec 5, n ≠ 0 → reg t n = reg s n) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofBitVec ((reg s 3).extractLsb' 0 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 1).toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 2).toNat).getD (a-start-8) 0
        else memoryBytes s.mem a := by
  have stop : reg s 4 + 8 = loan.base + BitVec.ofNat 64 (offset + 8) := by
    rw [slot, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have headerZero : reg s 0 = loan.base + BitVec.ofNat 64 0 := by simpa using header
  have startWrite : s.mem.canWrite (reg s 4) 8 = true := slot.symm ▸ writable offset 8 (by omega)
  have stopWrite : s.mem.canWrite (reg s 4 + 8) 8 = true := stop.symm ▸ writable (offset + 8) 8 (by omega)
  have countWrite : s.mem.canWrite (reg s 0) 1 = true := headerZero.symm ▸ writable 0 1 (by omega)
  obtain ⟨t, trace, run, length, finish, status, mem, sp, live, regs⟩ :=
    finalize_success base cont s running pc separate link image startWrite stopWrite countWrite
      (slot.symm ▸ code_apart_of_loans loanValid codeValid apart offset 8 (by omega))
      (stop.symm ▸ code_apart_of_loans loanValid codeValid apart (offset + 8) 8 (by omega))
      (headerZero.symm ▸ code_apart_of_loans loanValid codeValid apart 0 1 (by omega))
  refine ⟨t, trace, run, length, finish, status, sp, live, regs, ?_⟩
  have limit : loan.base.toNat + loan.size ≤ 2 ^ 64 := loanValid
  have firstAddr : BitVec.ofNat 64 (loan.base.toNat + offset) = reg s 4 := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, slot]
  have secondAddr : BitVec.ofNat 64 (loan.base.toNat + offset + 8) = reg s 4 + 8 := by
    rw [BitVec.ofNat_add, firstAddr]
    rfl
  rw [mem]
  have bytes := final_stores_bytes s.mem loan.base.toNat (loan.base.toNat + offset)
    ⟨reg s 1, reg s 2⟩ ((reg s 3).extractLsb' 0 8) (by omega) (by omega)
  have headerAddr : BitVec.ofNat 64 loan.base.toNat = reg s 0 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, header]
  rwa [firstAddr, secondAddr, headerAddr] at bytes

private def increaseCount : Instr := .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false
private def takeUpper : Instr := .logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 5) .LSL 0
private def noShift : Instr := .bCond .EQ 152

/-- The backward insertion loop dispatches to the final stores at its lower pointer. -/
theorem shift_backward_exit (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 176)
    (here : base + 176 ≠ cont) (next : base + 180 ≠ cont)
    (done : reg s 6 = reg s 4) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 2 ∧
      t.pc = base + 332 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, reg t r = reg s r) ∧ trace.flatMap (·.data) = [] := by
  let checked := (s.setPState (compareFlags (reg s 6) (reg s 4))).advancePC
  let final := checked.setPC (base + 332)
  have checkedPC : checked.pc = base + 180 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have eval : (program base).evalInst noShift checked = final := by
    change (if (compareFlags (reg s 6) (reg s 4)).z then checked.setPC (checked.pc + 152)
      else checked.advancePC) = _
    rw [compareZero, done, checkedPC]
    simp [final, BitVec.add_assoc]
  have compare := at_step (site := ⟨44, by decide⟩) (inst := compare 6 4) image
    pc running (pc.symm ▸ here) (by decide +kernel)
  rw [compareRegs] at compare
  have branch := at_step (site := ⟨45, by decide⟩) (inst := noShift) (s := checked) image
    checkedPC running (checkedPC.symm ▸ next) (by decide +kernel)
  rw [eval] at branch
  exact ⟨final, _, .next compare (.next branch (.nil final)), rfl, rfl, rfl, rfl, running, fun _ => rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- An under-capacity insertion increments the count before going to the shift or stores. -/
theorem insert_dispatch (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 160)
    (separate : ∀ offset ∈ ([160, 164, 168, 172] : List Word), base + offset ≠ cont)
    (room : reg s 3 ≠ reg s 6) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 4 ∧
      t.pc = base + 176 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 3 = reg s 3 + 1 ∧ reg t 6 = reg s 5 ∧
      (∀ n : BitVec 5, n ≠ 3#5 → n ≠ 6#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [] := by
  let checked := (s.setPState (compareFlags (reg s 3) (reg s 6))).advancePC
  let ready := checked.advancePC
  let incremented := (ready.writeReg64 (.gpr 3) (reg s 3 + 1)).advancePC
  let upper := (incremented.writeReg64 (.gpr 6) (reg s 5)).advancePC
  have at41 : checked.pc = base + 164 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at42 : ready.pc = base + 168 := by
    change checked.pc + 4 = _
    rw [at41, BitVec.add_assoc]
    rfl
  have at43 : incremented.pc = base + 172 := by
    change ready.pc + 4 = _
    rw [at42, BitVec.add_assoc]
    rfl
  have at44 : upper.pc = base + 176 := by
    change incremented.pc + 4 = _
    rw [at43, BitVec.add_assoc]
    rfl
  have fullEq : (program base).evalInst branchFull checked = ready := by
    change (if (compareFlags (reg s 3) (reg s 6)).z then checked.setPC (checked.pc + 44)
      else checked.advancePC) = _
    rw [compareZero]
    have notFull : reg s 3#5 ≠ reg s 6#5 := room
    simp [notFull, ready]
  have incEq : (program base).evalInst increaseCount ready = incremented := by
    simp [increaseCount, incremented, Program.evalInst, execInstWithSvc, evalAddSub,
      State.readReg, State.writeReg, addCarry, reg]
    rfl
  have upperEq : (program base).evalInst takeUpper incremented = upper := by
    simp [takeUpper, upper, incremented, ready, checked, Program.evalInst, execInstWithSvc,
      execLogicalShift, State.readReg, State.readReg64, State.writeReg, evalLogical, shiftVal,
      shift64, reg, State.setPState, State.advancePC, State.writeReg64, RegFile.read, RegFile.write]
  have value6 : reg upper 6 = reg s 5 := by
    simp [upper, incremented, ready, checked, reg, State.advancePC, State.readReg64,
      State.writeReg64, State.setPState, RegFile.read, RegFile.write]
  have step40 := at_step (site := ⟨40, by decide⟩) (inst := compare 3 6) image
    pc running (by rw [pc]; exact separate 160 (by decide)) (by decide +kernel)
  rw [compareRegs] at step40
  have step41 := at_step (site := ⟨41, by decide⟩) (inst := branchFull) (s := checked) image
    at41 running (by rw [at41]; exact separate 164 (by decide)) (by decide +kernel)
  rw [fullEq] at step41
  have step42 := at_step (site := ⟨42, by decide⟩) (inst := increaseCount) (s := ready) image
    at42 running (by rw [at42]; exact separate 168 (by decide)) (by decide +kernel)
  rw [incEq] at step42
  have step43 := at_step (site := ⟨43, by decide⟩) (inst := takeUpper) (s := incremented) image
    at43 running (by rw [at43]; exact separate 172 (by decide)) (by decide +kernel)
  rw [upperEq] at step43
  refine ⟨upper, _, .next step40 (.next step41 (.next step42 (.next step43 (.nil upper)))),
    rfl, at44, rfl, rfl, running, ?_, value6, ?_, rfl⟩
  · simp [upper, incremented, ready, checked, reg, State.advancePC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write]
  · intro n h3 h6
    simp [upper, incremented, ready, checked, reg, State.advancePC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, h3, h6]

/-- Appending at the scan end reaches the final stores without copying a slot. -/
theorem append_without_shift (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 160)
    (separate : ∀ offset ∈ ([160, 164, 168, 172, 176, 180] : List Word), base + offset ≠ cont)
    (room : reg s 3 ≠ reg s 6) (atEnd : reg s 4 = reg s 5) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 6 ∧
      t.pc = base + 332 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 3 = reg s 3 + 1 ∧
      (∀ n : BitVec 5, n ≠ 3#5 → n ≠ 6#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [] := by
  have frontSites : ∀ o ∈ ([160, 164, 168, 172] : List Word), base + o ≠ cont := by
    intro o h
    apply separate
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
    rcases h with q | q | q | q <;> simp [q]
  obtain ⟨u, front, path, len, atLoop, mem, sp, live, count, cursor, regs, data⟩ :=
    insert_dispatch base cont s image running pc frontSites room
  have equal : reg u 6 = reg u 4 := cursor.trans (atEnd.symm.trans (regs 4 (by decide) (by decide)).symm)
  obtain ⟨t, tail, exitPath, exitLen, exit, exitMem, exitSP, exitLive, exitRegs, exitData⟩ :=
    shift_backward_exit base cont u (mem.symm ▸ image) live atLoop (separate 176 (by decide))
      (separate 180 (by decide)) equal
  refine ⟨t, _, chain_append path exitPath, by simp [len, exitLen], exit, exitMem.trans mem,
    exitSP.trans sp, exitLive, (exitRegs 3).trans count,
    fun r h3 h6 => (exitRegs r).trans (regs r h3 h6), ?_⟩
  simp only [List.flatMap_append, data, exitData, List.nil_append]

private theorem disjoint_sites {base cont : Word}
    (inside : ∀ o : Word, o.toNat < 368 → base + o ≠ cont) (sites : List Word)
    (bounded : sites.all (fun o => o.toNat < 368) = true) :
    ∀ o ∈ sites, base + o ≠ cont := by
  intro o member
  exact inside o (of_decide_eq_true (List.all_eq_true.mp bounded o member))

set_option maxHeartbeats 2000000 in
/-- Exhausting the prefix scan appends to an under-capacity list and returns success. -/
theorem append_from_scan_end (base cont : Word) (s : State) (loan : Region) (offset : Nat)
    (running : s.status = .Running) (pc : s.pc = base + 56)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (link : reg s 30 = cont) (image : HasImage base s.mem)
    (loanValid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (writable : regionAllows s.mem.canWrite loan)
    (offsetPos : 0 < offset) (offsetFits : offset + 16 ≤ loan.size)
    (header : reg s 0 = loan.base) (slot : reg s 4 = loan.base + BitVec.ofNat 64 offset)
    (room : reg s 3 ≠ reg s 6) (atEnd : reg s 4 = reg s 5) :
    let start := loan.base.toNat + offset
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 13 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ n : BitVec 5, n ≠ 0 → n ≠ 3#5 → n ≠ 6#5 → reg t n = reg s n) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofBitVec ((reg s 3 + 1).extractLsb' 0 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 1).toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 2).toNat).getD (a-start-8) 0
        else memoryBytes s.mem a := by
  obtain ⟨insert, front, scan, m, atInsert, mInsert, spInsert, rInsert, regsInsert, _⟩ :=
    scan_exhausted base cont s image running pc (separate 56 (by decide)) (separate 60 (by decide)) atEnd
  have canInsert : reg insert 3 ≠ reg insert 6 := by rwa [regsInsert, regsInsert]
  have last : reg insert 4 = reg insert 5 := by rwa [regsInsert, regsInsert]
  obtain ⟨stores, middle, append, n, atStores, mStores, spStores, rStores, count, regsStores, _⟩ :=
    append_without_shift base cont insert (mInsert.symm ▸ image) rInsert atInsert
      (disjoint_sites separate _ (by decide)) canInsert last
  have same (r : BitVec 5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5) :
      reg stores r = reg s r := (regsStores r h3 h6).trans (regsInsert r)
  have mSame : stores.mem = s.mem := mStores.trans mInsert
  have linkStores : reg stores 30 = cont := (same 30 (by decide) (by decide)).trans link
  have headerStores : reg stores 0 = loan.base := (same 0 (by decide) (by decide)).trans header
  have slotStores : reg stores 4 = loan.base + BitVec.ofNat 64 offset :=
    (same 4 (by decide) (by decide)).trans slot
  obtain ⟨t, tail, finished, k, exitPc, exitStatus, exitSp, exitLive, exitRegs, exitMem⟩ :=
    finalize_in_loan base cont stores loan offset rStores atStores (disjoint_sites separate _ (by decide))
      linkStores (mSame.symm ▸ image) loanValid codeValid apart (mSame.symm ▸ writable)
      offsetPos offsetFits headerStores slotStores
  refine ⟨t, _, chain_append scan (chain_append append finished), ?_, exitPc, exitStatus,
    exitSp.trans (spStores.trans spInsert), exitLive, ?_, ?_⟩
  · simp [m, n, k]
  · intro r h0 h3 h6
    exact (exitRegs r h0).trans (same r h3 h6)
  · rw [mSame, count, regsInsert] at exitMem
    have start := same 1#5 (by decide) (by decide)
    have stop := same 2#5 (by decide) (by decide)
    have start' : reg stores 1 = reg s 1 := start
    have stop' : reg stores 2 = reg s 2 := stop
    rwa [start', stop'] at exitMem

set_option maxHeartbeats 2000000 in
/-- Supported request capacities reach the list count load without writing memory. -/
theorem accepted_capacity (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (entry : s.pc = base) (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (readable : s.mem.canRead (reg s 1 + 16) 8 = true)
    (ready : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6) :
    let cap := s.mem.read64 (reg s 1 + 16)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = (if cap = 4 then 3 else 5) ∧
      t.pc = base + 20 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 6 = cap ∧ (∀ n : BitVec 5, n ≠ 6#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [⟨.read, reg s 1 + 16, 8⟩] := by
  let cap := s.mem.read64 (reg s 1 + 16)
  let loaded := (s.writeReg64 (.gpr 6) cap).advancePC
  let checked4 := (loaded.setPState (compareFlags cap 4)).advancePC
  let skipped := checked4.advancePC
  let checked6 := (skipped.setPState (compareFlags cap 6)).advancePC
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
  have step0 := at_step (site := ⟨0, by decide⟩) (inst := loadCapacity) image
    (by simpa using entry) running
    (by rw [entry]; exact (by simpa using separate 0 (by decide))) (by decide +kernel)
  rw [loadEq] at step0
  have step1 := at_step (site := ⟨1, by decide⟩) (inst := cmp4) (s := loaded) image
    at1 running (by rw [at1]; exact separate 4 (by decide)) (by decide +kernel)
  have compare4Eq : (program base).evalInst cmp4 loaded = checked4 := by
    rw [cmp4, cmpCapacity, regLoad]
    rfl
  rw [compare4Eq] at step1
  have step2 := at_step (site := ⟨2, by decide⟩) (inst := branchFour) (s := checked4) image
    at2 running (by rw [at2]; exact separate 8 (by decide)) (by decide +kernel)
  rcases ready with cap4 | cap6
  · let final := checked4.setPC (base + 20)
    have branchEq : (program base).evalInst branchFour checked4 = final := by
      change (if (compareFlags cap 4).z then checked4.setPC (checked4.pc + 12)
        else checked4.advancePC) = _
      rw [compareZero, show cap = 4#64 from cap4, at2]
      simp [final, BitVec.add_assoc]
    rw [branchEq] at step2
    refine ⟨final, _, .next step0 (.next step1 (.next step2 (.nil final))),
      ?_, rfl, rfl, rfl, running, regLoad, ?_, rfl⟩
    · simp [show s.mem.read64 (reg s 1#5 + 16#64) = 4#64 from cap4]
    · intro i h
      simp [final, checked4, loaded, reg, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h]
  · let final := checked6.advancePC
    have skipEq : (program base).evalInst branchFour checked4 = skipped := by
      change (if (compareFlags cap 4).z then checked4.setPC (checked4.pc + 12)
        else checked4.advancePC) = _
      rw [compareZero, show cap = 6#64 from cap6]
      simp [skipped]
    rw [skipEq] at step2
    have step3 := at_step (site := ⟨3, by decide⟩) (inst := cmp6) (s := skipped) image
      at3 running (by rw [at3]; exact separate 12 (by decide)) (by decide +kernel)
    have compare6Eq : (program base).evalInst cmp6 skipped = checked6 := by
      rw [cmp6, cmpCapacity, regSkip]
      rfl
    rw [compare6Eq] at step3
    have keepEq : (program base).evalInst branchInvalid checked6 = final := by
      change (if !(compareFlags cap 6).z then checked6.setPC (checked6.pc + 336)
        else checked6.advancePC) = _
      rw [compareZero, show cap = 6#64 from cap6]
      simp [final]
    have step4 := at_step (site := ⟨4, by decide⟩) (inst := branchInvalid) (s := checked6) image
      at4 running (by rw [at4]; exact separate 16 (by decide)) (by decide +kernel)
    rw [keepEq] at step4
    refine ⟨final, _, .next step0 (.next step1 (.next step2 (.next step3 (.next step4 (.nil final))))),
      ?_, ?_, rfl, rfl, running, regLoad, ?_, rfl⟩
    · simp [show s.mem.read64 (reg s 1#5 + 16#64) = 6#64 from cap6]
    · change checked6.pc + 4 = _
      rw [at4, BitVec.add_assoc]
      rfl
    · intro i h
      simp [final, checked6, skipped, checked4, loaded, reg, State.advancePC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h]

private theorem flagsHigher (a b : Word) :
    ((compareFlags a b).c && !(compareFlags a b).z) = decide (b < a) := by
  rw [compareCarry, compareZero]
  by_cases same : a = b
  · simp [same]
  · have distinct : a.toNat ≠ b.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have ordered : b.toNat ≤ a.toNat ↔ b < a := by
      change b.toNat ≤ a.toNat ↔ b.toNat < a.toNat
      omega
    simp [same, ordered]

private def loadCount : Instr := .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0)
private def branchCount : Instr := .bCond .HI 324

/-- Load the count byte and dispatch an oversized list before any entry access. -/
theorem check_count (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 20)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (readable : s.mem.canRead (reg s 0) 1 = true) :
    let count := (s.mem.read8 (reg s 0)).zeroExtend 64
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 3 ∧
      t.pc = (if reg s 6 < count then base + 352 else base + 32) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 3 = count ∧
      (∀ n : BitVec 5, n ≠ 3#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [⟨.read, reg s 0, 1⟩] := by
  let count := (s.mem.read8 (reg s 0)).zeroExtend 64
  let loaded := (s.writeReg64 (.gpr 3) count).advancePC
  let checked := (loaded.setPState (compareFlags count (reg s 6))).advancePC
  let final := checked.setPC (if reg s 6 < count then base + 352 else base + 32)
  have at6 : loaded.pc = base + 24 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at7 : checked.pc = base + 28 := by
    change loaded.pc + 4 = _
    rw [at6, BitVec.add_assoc]
    rfl
  have loadEq : (program base).evalInst loadCount s = loaded := by
    have allowed : s.mem.canRead (s.regs.read 0#5) 1 = true := readable
    simp [loadCount, loaded, count, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      State.readReg64, allowed, reg]
  have countReg : reg loaded 3 = count := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have capReg : reg loaded 6 = reg s 6 := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have checkEq : (program base).evalInst (compare 3 6) loaded = checked := by
    rw [compareRegs, countReg, capReg]
  have branchEq : (program base).evalInst branchCount checked = final := by
    change (if (compareFlags count (reg s 6)).c && !(compareFlags count (reg s 6)).z
      then checked.setPC (checked.pc + 324) else checked.advancePC) = _
    rw [flagsHigher]
    by_cases excess : reg s 6#5 < count <;>
      simp [final, excess, at7, State.advancePC, State.setPC, BitVec.add_assoc]
  have step5 := at_step (site := ⟨5, by decide⟩) (inst := loadCount) image
    pc running (by rw [pc]; exact separate 20 (by decide)) (by decide +kernel)
  rw [loadEq] at step5
  have step6 := at_step (site := ⟨6, by decide⟩) (inst := compare 3 6) (s := loaded) image
    at6 running (by rw [at6]; exact separate 24 (by decide)) (by decide +kernel)
  rw [checkEq] at step6
  have step7 := at_step (site := ⟨7, by decide⟩) (inst := branchCount) (s := checked) image
    at7 running (by rw [at7]; exact separate 28 (by decide)) (by decide +kernel)
  rw [branchEq] at step7
  refine ⟨final, _, .next step5 (.next step6 (.next step7 (.nil final))),
    rfl, rfl, rfl, rfl, running, countReg, ?_, ?_⟩
  · intro n h
    simp [final, checked, loaded, reg, State.advancePC, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, h]
  · simp [observe, loadCount, compare, branchCount, evalAddrMode, reg]

private def readStop : Instr := .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 1) 8)
private def readStart : Instr := .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)
private def reverseBranch : Instr := .bCond .HI 308

set_option maxHeartbeats 2000000 in
/-- Validate the two unsigned range endpoints before computing the scan bounds. -/
theorem check_endpoints (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 32)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true) :
    let start := s.mem.read64 (reg s 1)
    let stop := s.mem.read64 (reg s 1 + 8)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 4 ∧
      t.pc = (if stop < start then base + 352 else base + 48) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 1 = start ∧ reg t 2 = stop ∧
      (∀ n : BitVec 5, n ≠ 1#5 → n ≠ 2#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [⟨.read, reg s 1 + 8, 8⟩, ⟨.read, reg s 1, 8⟩] := by
  let start := s.mem.read64 (reg s 1)
  let stop := s.mem.read64 (reg s 1 + 8)
  let withStop := (s.writeReg64 (.gpr 2) stop).advancePC
  let withStart := (withStop.writeReg64 (.gpr 1) start).advancePC
  let checked := (withStart.setPState (compareFlags start stop)).advancePC
  let final := checked.setPC (if stop < start then base + 352 else base + 48)
  have at9 : withStop.pc = base + 36 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at10 : withStart.pc = base + 40 := by
    change withStop.pc + 4 = _
    rw [at9, BitVec.add_assoc]
    rfl
  have at11 : checked.pc = base + 44 := by
    change withStart.pc + 4 = _
    rw [at10, BitVec.add_assoc]
    rfl
  have stopEq : (program base).evalInst readStop s = withStop := by
    have allowed : s.mem.canRead (s.regs.read 1#5 + 8#64) 8 = true := stopRead
    simp [readStop, withStop, stop, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      State.readReg64, allowed, reg]
  have startEq : (program base).evalInst readStart withStop = withStart := by
    have allowed : s.mem.canRead (s.regs.regs 1#5) 8 = true := startRead
    simp [readStart, withStart, start, withStop, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      State.readReg64, allowed, reg, State.advancePC, State.writeReg64, RegFile.read, RegFile.write]
  have startReg : reg withStart 1 = start := by
    simp [withStart, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have stopReg : reg withStart 2 = stop := by
    simp [withStart, withStop, reg, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have checkEq : (program base).evalInst (compare 1 2) withStart = checked := by
    rw [compareRegs, startReg, stopReg]
  have branchEq : (program base).evalInst reverseBranch checked = final := by
    change (if (compareFlags start stop).c && !(compareFlags start stop).z
      then checked.setPC (checked.pc + 308) else checked.advancePC) = _
    rw [flagsHigher]
    by_cases reverse : stop < start <;>
      simp [final, reverse, at11, State.advancePC, State.setPC, BitVec.add_assoc]
  have step8 := at_step (site := ⟨8, by decide⟩) (inst := readStop) image
    pc running (by rw [pc]; exact separate 32 (by decide)) (by decide +kernel)
  rw [stopEq] at step8
  have step9 := at_step (site := ⟨9, by decide⟩) (inst := readStart) (s := withStop) image
    at9 running (by rw [at9]; exact separate 36 (by decide)) (by decide +kernel)
  rw [startEq] at step9
  have step10 := at_step (site := ⟨10, by decide⟩) (inst := compare 1 2) (s := withStart) image
    at10 running (by rw [at10]; exact separate 40 (by decide)) (by decide +kernel)
  rw [checkEq] at step10
  have step11 := at_step (site := ⟨11, by decide⟩) (inst := reverseBranch) (s := checked) image
    at11 running (by rw [at11]; exact separate 44 (by decide)) (by decide +kernel)
  rw [branchEq] at step11
  refine ⟨final, _, .next step8 (.next step9 (.next step10 (.next step11 (.nil final)))),
    rfl, rfl, rfl, rfl, running, startReg, stopReg, ?_, ?_⟩
  · intro n h1 h2
    simp [final, checked, withStart, withStop, reg, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h1, h2]
  · simp [observe, readStart, readStop, compare, reverseBranch, evalAddrMode, reg, withStop,
      State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private def initCursor : Instr := .addSubImm .W64 .ADD (.gpr 4) (.gpr 0) 8 false
private def initPast : Instr := .addSubShift .W64 .ADD (.gpr 5) (.gpr 4) (.gpr 3) .LSL 4

/-- Compute the cursor and end of the active range array. -/
theorem init_scan (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 48)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 2 ∧
      t.pc = base + 56 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 4 = reg s 0 + 8 ∧ reg t 5 = reg s 0 + 8 + (reg s 3 <<< (4 : Nat)) ∧
      (∀ n : BitVec 5, n ≠ 4#5 → n ≠ 5#5 → reg t n = reg s n) ∧
      trace.flatMap (·.data) = [] := by
  let cursor := reg s 0 + 8
  let middle := (s.writeReg64 (.gpr 4) cursor).advancePC
  let final := (middle.writeReg64 (.gpr 5) (cursor + (reg s 3 <<< (4 : Nat)))).advancePC
  have at13 : middle.pc = base + 52 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have firstEq : (program base).evalInst initCursor s = middle := by
    simp [initCursor, middle, cursor, Program.evalInst, execInstWithSvc,
      evalAddSub, State.readReg, State.writeReg, addCarry, reg]
  have secondEq : (program base).evalInst initPast middle = final := by
    simp [initPast, final, middle, Program.evalInst, execInstWithSvc, evalAddSub,
      State.readReg, State.writeReg, addCarry, reg, shiftVal, shift64,
      State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have step12 := at_step (site := ⟨12, by decide⟩) (inst := initCursor) image
    pc running (by rw [pc]; exact separate 48 (by decide)) (by decide +kernel)
  rw [firstEq] at step12
  have step13 := at_step (site := ⟨13, by decide⟩) (inst := initPast) (s := middle) image
    at13 running (by rw [at13]; exact separate 52 (by decide)) (by decide +kernel)
  rw [secondEq] at step13
  refine ⟨final, _, .next step12 (.next step13 (.nil final)),
    rfl, ?_, rfl, rfl, running, ?_, ?_, ?_, rfl⟩
  · change middle.pc + 4 = _
    rw [at13, BitVec.add_assoc]
    rfl
  · simp [final, middle, cursor, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [final, middle, cursor, reg, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  · intro n h4 h5
    simp [final, middle, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
      RegFile.write, h4, h5]

set_option maxHeartbeats 2000000 in
/-- The physical entry path validates a supported request and sets up the prefix scan. -/
theorem enter_scan (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1)) :
    let cap := s.mem.read64 (reg s 1 + 16)
    let count := (s.mem.read8 (reg s 0)).zeroExtend 64
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = (if cap = 4 then 12 else 14) ∧
      t.pc = base + 56 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 1 = s.mem.read64 (reg s 1) ∧ reg t 2 = s.mem.read64 (reg s 1 + 8) ∧
      reg t 3 = count ∧ reg t 4 = reg s 0 + 8 ∧
      reg t 5 = reg s 0 + 8 + (count <<< (4 : Nat)) ∧ reg t 6 = cap ∧
      (∀ n : BitVec 5, n = 0#5 ∨ 6#5 < n → reg t n = reg s n) ∧
      trace.flatMap (·.data) =
        [⟨.read, reg s 1 + 16, 8⟩, ⟨.read, reg s 0, 1⟩,
          ⟨.read, reg s 1 + 8, 8⟩, ⟨.read, reg s 1, 8⟩] := by
  obtain ⟨withCap, capTrace, capPath, capLength, capPC, capMem, capSP, capRunning,
    cap, capRegs, capData⟩ := accepted_capacity base cont s image running pc separate capRead supported
  have withCapHeader : reg withCap 0 = reg s 0 := capRegs _ (by decide)
  have headerOk : withCap.mem.canRead (reg withCap 0) 1 = true := by
    rwa [capMem, withCapHeader]
  obtain ⟨withCount, countTrace, countPath, countLength, countPC, countMem, countSP, countRunning,
    n, countRegs, countData⟩ :=
    check_count base cont withCap (capMem.symm ▸ image) capRunning capPC separate headerOk
  have toRead : withCount.pc = base + 32 := by
    rwa [cap, capMem, withCapHeader, if_neg countFits] at countPC
  have withCountMem : withCount.mem = s.mem := countMem.trans capMem
  have preservedCounts (n : BitVec 5) (h3 : n ≠ 3#5) (h6 : n ≠ 6#5) :
      reg withCount n = reg s n := (countRegs n h3).trans (capRegs n h6)
  have withCountArg : reg withCount 1 = reg s 1 := preservedCounts _ (by decide) (by decide)
  have startOk : withCount.mem.canRead (reg withCount 1) 8 = true := by
    rwa [withCountMem, withCountArg]
  have stopOk : withCount.mem.canRead (reg withCount 1 + 8) 8 = true := by
    rwa [withCountMem, withCountArg]
  obtain ⟨bounds, endpointTrace, endpointPath, endpointLength, endpointPC, endpointMem, endpointSP,
    endpointRunning, first, last, endpointRegs, endpointData⟩ :=
    check_endpoints base cont withCount (withCountMem.symm ▸ image) countRunning toRead separate startOk stopOk
  have toInit : bounds.pc = base + 48 := by
    rwa [withCountMem, withCountArg, if_neg ordered] at endpointPC
  have boundsMem : bounds.mem = s.mem := endpointMem.trans withCountMem
  obtain ⟨t, initTrace, initPath, initLength, initPC, initMem, initSP, initRunning,
    cursor, upper, initRegs, initData⟩ :=
    init_scan base cont bounds (boundsMem.symm ▸ image) endpointRunning toInit separate
  have boundsCount : reg bounds 3 = (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rw [endpointRegs _ (by decide) (by decide), n, capMem, withCapHeader]
  have boundsHeader : reg bounds 0 = reg s 0 :=
    (endpointRegs _ (by decide) (by decide)).trans (preservedCounts _ (by decide) (by decide))
  have boundsCap : reg bounds 6 = s.mem.read64 (reg s 1 + 16) :=
    (endpointRegs _ (by decide) (by decide)).trans ((countRegs _ (by decide)).trans cap)
  refine ⟨t, _, chain_append capPath (chain_append countPath (chain_append endpointPath initPath)),
    ?_, initPC, initMem.trans boundsMem, initSP.trans (endpointSP.trans (countSP.trans capSP)),
    initRunning, ?_, ?_, ?_, cursor.trans (congrArg (· + 8) boundsHeader), ?_,
    (initRegs _ (by decide) (by decide)).trans boundsCap, ?_, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, capLength, countLength,
      endpointLength, initLength]
    split <;> decide
  · rw [initRegs _ (by decide) (by decide), first, withCountMem, withCountArg]
  · rw [initRegs _ (by decide) (by decide), last, withCountMem, withCountArg]
  · exact (initRegs _ (by decide) (by decide)).trans boundsCount
  · rw [upper, boundsHeader, boundsCount]
  · intro r hi
    have diffs : r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 := by
      rcases hi with rfl | hi
      · decide
      · change 6 < r.toNat at hi
        bv_omega
    exact (initRegs r diffs.2.2.2.1 diffs.2.2.2.2.1).trans
      ((endpointRegs r diffs.1 diffs.2.1).trans (preservedCounts r diffs.2.2.1 diffs.2.2.2.2.2))
  · simp only [List.flatMap_append, capData, countData, endpointData, initData]
    rw [withCapHeader, withCountArg]
    rfl

/-- A legal request with room and all existing ranges earlier appends directly. -/
theorem append_from_entry (base cont : Word) (s : State) (loan : Region) (n : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n)
    (room : BitVec.ofNat 64 n < s.mem.read64 (reg s 1 + 16))
    (earlier : ∀ i < n, let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1))
    (link : reg s 30 = cont)
    (loanValid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (writable : regionAllows s.mem.canWrite loan)
    (offsetFits : 8 + 16 * n + 16 ≤ loan.size)
    (header : reg s 0 = loan.base) :
    let start := loan.base.toNat + (8 + 16 * n)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧
      trace.length = (if s.mem.read64 (reg s 1 + 16) = 4 then 12 else 14) + 7 * n + 13 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then
        UInt8.ofBitVec ((BitVec.ofNat 64 n + 1).extractLsb' 0 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (s.mem.read64 (reg s 1)).toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (s.mem.read64 (reg s 1 + 8)).toNat).getD (a-start-8) 0
        else memoryBytes s.mem a := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rw [count]
    bv_omega
  obtain ⟨scan, front, enter, frontLength, scanPC, scanMem, scanSP, scanRun,
    argStart, argStop, scanCount, cursor, upper, cap, regs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead
      supported countFits ordered
  have scaled : BitVec.ofNat 64 n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mul_comm 16]
  rw [count] at scanCount
  rw [count, scaled] at upper
  have stepsEarlier (i : Nat) (hi : i < n) :
      let p := prefixPointer i (reg scan 4)
      p ≠ reg scan 5 ∧ scan.mem.canRead (p + 8) 8 = true ∧ scan.mem.read64 (p + 8) < reg scan 1 := by
    rw [cursor, upper, scanMem, argStart]
    exact earlier i hi
  obtain ⟨last, middle, skip, middleLength, lastPC, lastMem, lastSP, lastRun, lastPtr, lastRegs, _⟩ :=
    scan_skip_prefix base cont n scan (scanMem.symm ▸ image) scanRun scanPC
      (disjoint_sites separate _ (by decide)) stepsEarlier
  have same (r : BitVec 5) (h4 : r ≠ 4#5) (h8 : r ≠ 8#5) : reg last r = reg scan r :=
    lastRegs r h4 h8
  have lastHeader : reg last 0 = loan.base :=
    (same _ (by decide) (by decide)).trans ((regs _ (Or.inl rfl)).trans header)
  have lastLink : reg last 30 = cont :=
    (same _ (by decide) (by decide)).trans ((regs _ (Or.inr (by decide))).trans link)
  have slot : reg last 4 = loan.base + BitVec.ofNat 64 (8 + 16 * n) := by
    rw [lastPtr, cursor, header, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have atEnd : reg last 4 = reg last 5 := by
    rw [lastPtr, cursor, same 5 (by decide) (by decide), upper]
  have lastRoom : reg last 3 ≠ reg last 6 := by
    rw [same 3 (by decide) (by decide), same 6 (by decide) (by decide), scanCount, cap]
    bv_omega
  have lastMemory := lastMem.trans scanMem
  obtain ⟨t, tail, append, tailLength, exit, ok, sp, live, exitRegs, finalMem⟩ :=
    append_from_scan_end base cont last loan (8 + 16 * n) lastRun (lastPC.trans scanPC)
      separate lastLink (lastMemory.symm ▸ image) loanValid codeValid apart
      (lastMemory.symm ▸ writable) (by omega) offsetFits lastHeader slot lastRoom atEnd
  refine ⟨t, (front ++ middle) ++ tail, chain_append (chain_append enter skip) append,
    ?_, exit, ok, sp.trans (lastSP.trans scanSP), live, ?_, ?_⟩
  · rw [List.length_append, List.length_append, frontLength, middleLength, tailLength]
  · intro r hi
    change 8 < r.toNat at hi
    have different : r ≠ 0 ∧ r ≠ 3#5 ∧ r ≠ 6#5 ∧ r ≠ 4#5 ∧ r ≠ 8#5 ∧ 6#5 < r := by
      bv_omega
    exact (exitRegs r different.1 different.2.1 different.2.2.1).trans
      ((same r different.2.2.2.1 different.2.2.2.2.1).trans
        (regs r (Or.inr different.2.2.2.2.2)))
  · rwa [same 3 (by decide) (by decide), same 1 (by decide) (by decide),
      same 2 (by decide) (by decide), scanCount, argStart, argStop, lastMemory] at finalMem

/-- A supported capacity with invalid count or endpoints returns without a write. -/
theorem invalid_fields_return (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (invalid : s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 ∨
      s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (link : reg s 30 = cont) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 14 ∧
      t.pc = cont ∧ reg t 0 = 2 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 6#5 < r → reg t r = reg s r) := by
  obtain ⟨withCap, capTrace, capPath, capLength, capPC, capMem, capSP, capRunning,
    cap, capRegs, _⟩ := accepted_capacity base cont s image running pc separate capRead supported
  have withCapHeader : reg withCap 0 = reg s 0 := capRegs _ (by decide)
  have headerOk : withCap.mem.canRead (reg withCap 0) 1 = true := by
    rwa [capMem, withCapHeader]
  obtain ⟨checked, countTrace, countPath, countLength, countPC, countMem, countSP,
    countRunning, _, countRegs, _⟩ :=
      check_count base cont withCap (capMem.symm ▸ image) capRunning capPC separate headerOk
  have checkedMem := countMem.trans capMem
  have checkedSP := countSP.trans capSP
  have checkedReg (r : BitVec 5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5) :
      reg checked r = reg s r := (countRegs r h3).trans (capRegs r h6)
  have head := chain_append capPath countPath
  have headLength : (capTrace ++ countTrace).length ≤ 8 := by
    rw [List.length_append, countLength, capLength]
    split <;> decide
  have ready (u : State) (front : List Obs) (steps : Chain (locatedTransition base cont) s front u)
      (duration : front.length ≤ 12) (atExit : u.pc = base + 352)
      (sameMem : u.mem = s.mem) (sameSP : u.sp = s.sp) (live : u.status = .Running)
      (sameReg : ∀ r : BitVec 5, 6#5 < r → reg u r = reg s r) :
      ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 14 ∧
        t.pc = cont ∧ reg t 0 = 2 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
        (∀ r : BitVec 5, 6#5 < r → reg t r = reg s r) := by
    have nextPC : u.pc + 4 = base + 356 := by rw [atExit, BitVec.add_assoc]; rfl
    obtain ⟨t, back, tail, stepsTail, ret, result, mem, sp, liveRet, regs⟩ :=
      exit_invalid base cont u (sameMem.symm ▸ image) live atExit
        (atExit.symm ▸ separate 352 (by decide)) (nextPC.symm ▸ separate 356 (by decide))
        ((sameReg 30 (by decide)).trans link)
    refine ⟨t, _, chain_append steps tail, ?_, ret, result, mem.trans sameMem, sp.trans sameSP,
      liveRet, ?_⟩
    · rw [List.length_append, stepsTail]
      omega
    · intro r high
      exact (regs r (by bv_omega)).trans (sameReg r high)
  by_cases oversize : s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64
  · rw [cap, capMem, withCapHeader, if_pos oversize] at countPC
    exact ready checked _ head (by omega) countPC checkedMem checkedSP countRunning
      (fun r hi => checkedReg r (by bv_omega) (by bv_omega))
  · rw [cap, capMem, withCapHeader, if_neg oversize] at countPC
    have reversed := invalid.resolve_left oversize
    have args : reg checked 1 = reg s 1 := checkedReg _ (by decide) (by decide)
    have startOk : checked.mem.canRead (reg checked 1) 8 = true := by rwa [checkedMem, args]
    have stopOk : checked.mem.canRead (reg checked 1 + 8) 8 = true := by rwa [checkedMem, args]
    obtain ⟨endpoints, endpointTrace, endpointPath, endpointLength, endpointPC, endpointMem, endpointSP,
      endpointRunning, _, _, endpointRegs, _⟩ := check_endpoints base cont checked
        (checkedMem.symm ▸ image) countRunning countPC separate startOk stopOk
    rw [checkedMem, args, if_pos reversed] at endpointPC
    exact ready endpoints _ (chain_append head endpointPath)
      (by rw [List.length_append, endpointLength]; omega)
      endpointPC (endpointMem.trans checkedMem) (endpointSP.trans checkedSP) endpointRunning
      (fun r hi => (endpointRegs r (by bv_omega) (by bv_omega)).trans
        (checkedReg r (by bv_omega) (by bv_omega)))

/-- A scan at a disjoint position reaches the insertion dispatch. -/
theorem scan_gap_dispatch (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 56)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (gap : reg s 4 = reg s 5 ∨
      (s.mem.canRead (reg s 4 + 8) 8 = true ∧ s.mem.canRead (reg s 4) 8 = true ∧
        (reg s 1).toNat ≤ (s.mem.read64 (reg s 4 + 8)).toNat ∧
        reg s 2 < s.mem.read64 (reg s 4))) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 8 ∧
      t.pc = base + 160 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) := by
  by_cases atEnd : reg s 4 = reg s 5
  · obtain ⟨u, front, path, len, next, mem, sp, run, regs, _⟩ :=
      scan_exhausted base cont s image running pc (separate 56 (by decide))
        (separate 60 (by decide)) atEnd
    exact ⟨u, front, path, by omega, next, mem, sp, run, fun r _ _ => regs r⟩
  · obtain ⟨readStop, readStart, endOrder, gapOrder⟩ := gap.resolve_left atEnd
    obtain ⟨u, front, path, len, next, mem, sp, run, regs, _, _⟩ :=
      scan_candidate base cont s image running pc (disjoint_sites separate _ (by decide))
        atEnd readStop endOrder
    have ptr : reg u 4 = reg s 4 := regs _ (by decide)
    have stop : reg u 2#5 = reg s 2#5 := regs _ (by decide)
    have read : u.mem.canRead (reg u 4) 8 = true := by rwa [mem, ptr]
    obtain ⟨v, tail, pathT, lenT, nextT, memT, spT, runT, regsT, _, _⟩ :=
      test_candidate base cont u (mem.symm ▸ image) run next
        (disjoint_sites separate _ (by decide)) read
    rw [mem, ptr, stop, if_pos (show reg s 2#5 < s.mem.read64 (reg s 4) from gapOrder)] at nextT
    exact ⟨v, _, chain_append path pathT, by simp [len, lenT], nextT, memT.trans mem,
      spT.trans sp, runT, fun r h7 h8 => (regsT r h7).trans (regs r h8)⟩

/-- A full ACK scan that finds a gap cannot modify the list. -/
theorem reject_ack_at_gap (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 56)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (count : reg s 3 = 6) (capacity : reg s 6 = 6) (link : reg s 30 = cont)
    (gap : reg s 4 = reg s 5 ∨
      (s.mem.canRead (reg s 4 + 8) 8 = true ∧ s.mem.canRead (reg s 4) 8 = true ∧
        (reg s 1).toNat ≤ (s.mem.read64 (reg s 4 + 8)).toNat ∧
        reg s 2 < s.mem.read64 (reg s 4))) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 14 ∧
      t.pc = cont ∧ reg t 0 = 1 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) := by
  obtain ⟨u, front, path, length, atBranch, memory, stack, live, same⟩ :=
    scan_gap_dispatch base cont s image running pc separate gap
  have countU := (same 3 (by decide) (by decide)).trans count
  have capU := (same 6 (by decide) (by decide)).trans capacity
  have linkU := (same 30 (by decide) (by decide)).trans link
  obtain ⟨t, tail, endPath, len, ret, result, memoryT, stackT, runT, regs⟩ :=
    reject_full_ack base cont u (memory.symm ▸ image) live atBranch
      (disjoint_sites separate _ (by decide)) (countU.trans capU.symm) capU linkU
  refine ⟨t, _, chain_append path endPath, ?_, ret, result, memoryT.trans memory,
    stackT.trans stack, runT, fun r h => (regs r (by bv_omega)).trans
      (same r (by bv_omega) (by bv_omega))⟩
  rw [List.length_append, len]
  omega

/-- A full, well-sized ACK request follows the scan until its disjoint position. -/
theorem reject_ack_from_entry (base cont : Word) (s : State) (index : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (capacity : s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (count : (s.mem.read8 (reg s 0)).zeroExtend 64 = 6)
    (earlier : ∀ i < index, let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 104 ∧ s.mem.canRead (ptr + 8#64) 8 = true ∧
      s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1))
    (gap : let ptr := prefixPointer index (reg s 0 + 8)
      ptr = reg s 0 + 104 ∨
        (s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.canRead ptr 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (ptr + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 ptr))
    (link : reg s 30 = cont) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 28 + 7 * index ∧
      t.pc = cont ∧ reg t 0 = 1 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rw [capacity, count]
    decide
  obtain ⟨scan, front, enter, frontLength, scanPC, scanMem, scanSP, scanRun,
    argStart, argStop, scanCount, cursor, upper, cap, regs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead
      (Or.inr capacity) countFits ordered
  rw [count] at upper scanCount
  rw [capacity] at cap frontLength
  have upperEq : reg scan 5 = reg s 0 + 104 := by
    rw [upper, BitVec.add_assoc]
    rfl
  have stepsEarlier (i : Nat) (hi : i < index) :
      let p := prefixPointer i (reg scan 4)
      p ≠ reg scan 5 ∧ scan.mem.canRead (p + 8) 8 = true ∧ scan.mem.read64 (p + 8) < reg scan 1 := by
    rw [cursor, upperEq, scanMem, argStart]
    exact earlier i hi
  obtain ⟨last, middle, skip, middleLength, lastPC, lastMem, lastSP, lastRun, lastPtr, lastRegs, _⟩ :=
    scan_skip_prefix base cont index scan (scanMem.symm ▸ image) scanRun scanPC
      (disjoint_sites separate _ (by decide)) stepsEarlier
  have same (r : BitVec 5) (h4 : r ≠ 4#5) (h8 : r ≠ 8#5) : reg last r = reg scan r :=
    lastRegs r h4 h8
  have ptr : reg last 4 = prefixPointer index (reg s 0 + 8) := by
    rw [lastPtr, cursor, prefixPointer_add]
  have lastMemory := lastMem.trans scanMem
  have lastEnd : reg last 5 = reg s 0 + 104 := (same 5 (by decide) (by decide)).trans upperEq
  have lastStart : reg last 1 = s.mem.read64 (reg s 1) :=
    (same 1 (by decide) (by decide)).trans argStart
  have lastStop : reg last 2 = s.mem.read64 (reg s 1 + 8) :=
    (same 2 (by decide) (by decide)).trans argStop
  have gapAtLast : reg last 4 = reg last 5 ∨
      (last.mem.canRead (reg last 4 + 8) 8 = true ∧ last.mem.canRead (reg last 4) 8 = true ∧
        (reg last 1).toNat ≤ (last.mem.read64 (reg last 4 + 8)).toNat ∧
        reg last 2 < last.mem.read64 (reg last 4)) := by
    rw [ptr, lastEnd, lastMemory, lastStart, lastStop]
    exact gap
  have lastLink := (same 30 (by decide) (by decide)).trans ((regs 30 (Or.inr (by decide))).trans link)
  obtain ⟨t, tail, reject, tailLength, exit, status, mem, sp, live, exitRegs⟩ :=
    reject_ack_at_gap base cont last (lastMemory.symm ▸ image) lastRun (lastPC.trans scanPC)
      separate ((same 3 (by decide) (by decide)).trans scanCount)
      ((same 6 (by decide) (by decide)).trans cap) lastLink gapAtLast
  refine ⟨t, (front ++ middle) ++ tail, chain_append (chain_append enter skip) reject,
    ?_, exit, status, mem.trans lastMemory, sp.trans (lastSP.trans scanSP), live, ?_⟩
  · rw [List.length_append, List.length_append, frontLength, middleLength]
    have h : ¬ (6 : Word) = 4 := by decide
    simp only [if_neg h]
    omega
  · intro r hi
    exact (exitRegs r hi).trans ((same r (by bv_omega) (by bv_omega)).trans
      (regs r (Or.inr (by bv_omega))))

private def lowerShiftPointer : Instr := .addSubImm .W64 .SUB (.gpr 6) (.gpr 6) 16 false
private def loadShiftStart : Instr := .ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 6) 0)
private def loadShiftStop : Instr := .ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)
private def saveShiftStart : Instr := .str .X64 (.gpr 7) (.Offset (.gpr 6) 16)
private def saveShiftStop : Instr := .str .X64 (.gpr 8) (.Offset (.gpr 6) 24)
private def loopShift : Instr := .b (-28)

set_option maxHeartbeats 3500000 in
/-- A backward shift snapshots the two source words before writing the higher slot. -/
theorem shift_backward_step (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 176)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (pending : reg s 6 ≠ reg s 4)
    (readStart : s.mem.canRead (reg s 6 - 16) 8 = true)
    (readStop : s.mem.canRead (reg s 6 - 16 + 8) 8 = true)
    (writeStart : s.mem.canWrite (reg s 6 - 16 + 16) 8 = true)
    (writeStop : s.mem.canWrite (reg s 6 - 16 + 24) 8 = true)
    (apartStart : CodeApart base (reg s 6 - 16 + 16) 8)
    (apartStop : CodeApart base (reg s 6 - 16 + 24) 8) :
    let ptr := reg s 6 - 16
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 8 ∧
      t.pc = s.pc ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 6 = ptr ∧
      (∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      t.mem = (s.mem.write64 (ptr + 16) (s.mem.read64 ptr)).write64
        (ptr + 24) (s.mem.read64 (ptr + 8)) := by
  let ptr := reg s 6 - 16
  let start := s.mem.read64 ptr
  let stop := s.mem.read64 (ptr + 8)
  let m1 := s.mem.write64 (ptr + 16) start
  let m2 := m1.write64 (ptr + 24) stop
  let checked := (s.setPState (compareFlags (reg s 6) (reg s 4))).advancePC
  let more := checked.advancePC
  let lower := (more.writeReg64 (.gpr 6) ptr).advancePC
  let loadStart := (lower.writeReg64 (.gpr 7) start).advancePC
  let loadStop := (loadStart.writeReg64 (.gpr 8) stop).advancePC
  let storeStart := ({loadStop with mem := m1} : State).advancePC
  let storeStop := ({storeStart with mem := m2} : State).advancePC
  let back := storeStop.setPC s.pc
  have pc44 : s.pc = base + BitVec.ofNat 64 (4*44) := pc
  have pc45 : checked.pc = base + 180 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc46 : more.pc = base + 184 := by
    change checked.pc + 4 = _
    rw [pc45, BitVec.add_assoc]
    rfl
  have pc47 : lower.pc = base + 188 := by
    change more.pc + 4 = _
    rw [pc46, BitVec.add_assoc]
    rfl
  have pc48 : loadStart.pc = base + 192 := by
    change lower.pc + 4 = _
    rw [pc47, BitVec.add_assoc]
    rfl
  have pc49 : loadStop.pc = base + 196 := by
    change loadStart.pc + 4 = _
    rw [pc48, BitVec.add_assoc]
    rfl
  have pc50 : storeStart.pc = base + 200 := by
    change loadStop.pc + 4 = _
    rw [pc49, BitVec.add_assoc]
    rfl
  have pc51 : storeStop.pc = base + 204 := by
    change storeStart.pc + 4 = _
    rw [pc50, BitVec.add_assoc]
    rfl
  have branch : (program base).evalInst noShift checked = more := by
    change (if (compareFlags (reg s 6) (reg s 4)).z then checked.setPC (checked.pc + 152)
      else checked.advancePC) = _
    rw [compareZero]
    simp [show reg s 6#5 ≠ reg s 4#5 from pending, more]
  have decrement : (program base).evalInst lowerShiftPointer more = lower := by
    change (more.writeReg64 (.gpr 6) (AddWithCarry64 (reg s 6) (~~~(16 : Word)) true).1).advancePC = _
    rw [subtractCarry]
  have r6a : reg lower 6 = ptr := by
    simp [lower, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have r6b : reg loadStart 6 = ptr := by
    simpa [loadStart, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using r6a
  have r6c : reg loadStop 6 = ptr := by
    simpa [loadStop, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using r6b
  have r7c : reg loadStop 7 = start := by
    simp [loadStop, loadStart, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have r8c : reg loadStop 8 = stop := by
    simp [loadStop, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have readA : (program base).evalInst loadShiftStart lower = loadStart := by
    have address : lower.readReg64 (.gpr 6#5) = ptr := r6a
    have allowed : lower.mem.canRead ptr 8 = true := readStart
    simp [loadShiftStart, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      address, allowed] <;> rfl
  have readB : (program base).evalInst loadShiftStop loadStart = loadStop := by
    have address : loadStart.readReg64 (.gpr 6#5) = ptr := r6b
    have allowed : loadStart.mem.canRead (ptr + 8#64) 8 = true := readStop
    simp [loadShiftStop, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      address, allowed] <;> rfl
  have writeA : (program base).evalInst saveShiftStart loadStop = storeStart := by
    have address : loadStop.readReg64 (.gpr 6#5) = ptr := r6c
    have value : loadStop.readReg64 (.gpr 7#5) = start := r7c
    have allowed : loadStop.mem.canWrite (ptr + 16#64) 8 = true := writeStart
    simp [saveShiftStart, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized,
      address, value, allowed] <;> rfl
  have writeB : (program base).evalInst saveShiftStop storeStart = storeStop := by
    have address : storeStart.readReg64 (.gpr 6#5) = ptr := by
      simp only [storeStart, State.advancePC, State.readReg64]
      exact r6c
    have value : storeStart.readReg64 (.gpr 8#5) = stop := by
      simp only [storeStart, State.advancePC, State.readReg64]
      exact r8c
    have allowed : storeStart.mem.canWrite (ptr + 24#64) 8 = true := by
      change m1.canWrite (ptr + 24#64) 8 = true
      dsimp only [m1]
      rw [writable_write64]
      exact writeStop
    simp [saveShiftStop, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized,
      address, value, allowed] <;> rfl
  have loop : (program base).evalInst loopShift storeStop = back := by
    change storeStop.setPC (storeStop.pc + BitVec.ofInt 64 (-28)) = storeStop.setPC s.pc
    rw [pc51, pc, BitVec.add_assoc]
    rfl
  have step44 := at_step (site := ⟨44, by decide⟩) (inst := compare 6 4) image
    pc44 running (by rw [pc]; exact separate 176 (by decide)) (by decide +kernel)
  rw [compareRegs] at step44
  have step45 := at_step (site := ⟨45, by decide⟩) (inst := noShift) (s := checked) image
    pc45 running (by rw [pc45]; exact separate 180 (by decide)) (by decide +kernel)
  rw [branch] at step45
  have step46 := at_step (site := ⟨46, by decide⟩) (inst := lowerShiftPointer) (s := more) image
    pc46 running (by rw [pc46]; exact separate 184 (by decide)) (by decide +kernel)
  rw [decrement] at step46
  have step47 := at_step (site := ⟨47, by decide⟩) (inst := loadShiftStart) (s := lower) image
    pc47 running (by rw [pc47]; exact separate 188 (by decide)) (by decide +kernel)
  rw [readA] at step47
  have step48 := at_step (site := ⟨48, by decide⟩) (inst := loadShiftStop) (s := loadStart) image
    pc48 running (by rw [pc48]; exact separate 192 (by decide)) (by decide +kernel)
  rw [readB] at step48
  have step49 := at_step (site := ⟨49, by decide⟩) (inst := saveShiftStart) (s := loadStop) image
    pc49 running (by rw [pc49]; exact separate 196 (by decide)) (by decide +kernel)
  rw [writeA] at step49
  have m1Image : HasImage base m1 := image_write64 image apartStart start
  have step50 := at_step (site := ⟨50, by decide⟩) (inst := saveShiftStop) (s := storeStart) m1Image
    pc50 running (by rw [pc50]; exact separate 200 (by decide)) (by decide +kernel)
  rw [writeB] at step50
  have m2Image : HasImage base m2 := image_write64 m1Image apartStop stop
  have step51 := at_step (site := ⟨51, by decide⟩) (inst := loopShift) (s := storeStop) m2Image
    pc51 running (by rw [pc51]; exact separate 204 (by decide)) (by decide +kernel)
  rw [loop] at step51
  refine ⟨back, _, .next step44 (.next step45 (.next step46 (.next step47 (.next step48
    (.next step49 (.next step50 (.next step51 (.nil back)))))))), rfl, rfl, rfl, running, r6c, ?_, rfl⟩
  intro r h6 h7 h8
  simp [back, storeStop, storeStart, loadStop, loadStart, lower, more, checked, reg,
    State.advancePC, State.setPC, State.setPState, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, h6, h7, h8]

set_option maxHeartbeats 2800000 in
/-- The insertion loop shifts a bounded suffix one slot higher within the list loan. -/
theorem shift_backward_loop (base cont : Word) (loan : Region) (offset n : Nat) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 176)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (offset + 16 * n)) (writable : regionAllows s.mem.canWrite loan)
    (room : offset + 16 * n + 16 ≤ loan.size) (offsetRows : 8 ≤ offset)
    (first : reg s 4 = loan.base + BitVec.ofNat 64 offset)
    (cursor : reg s 6 = loan.base + BitVec.ofNat 64 (offset + 16 * n)) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 8 * n ∧
      t.pc = s.pc ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 6 = reg t 4 ∧
      (∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      regionAllows t.mem.canWrite loan ∧ HasImage base t.mem ∧
      memoryBytes t.mem = shiftBytes (memoryBytes s.mem) (loan.base.toNat + offset)
        (loan.base.toNat + offset + 16 * n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], .nil s, rfl, rfl, rfl, running, ?_, fun _ _ _ _ => rfl, writable, image, ?_⟩
    · exact (by simpa using cursor : reg s 6 = loan.base + BitVec.ofNat 64 offset).trans first.symm
    · funext a
      have noop : ¬ (loan.base.toNat + offset + 16 ≤ a ∧ a < loan.base.toNat + offset + 16) := by omega
      simp only [shiftBytes, Nat.mul_zero, Nat.add_zero, if_neg noop]
  | succ n ih =>
    let off := offset + 16 * n
    let edge := loan.base.toNat + off
    let ptr := loan.base + BitVec.ofNat 64 off
    have address : reg s 6 - 16 = ptr := by
      rw [cursor, show offset + 16 * (n + 1) = off + 16 by dsimp [off]; omega,
        BitVec.ofNat_add, ← BitVec.add_assoc]
      change ptr + 16#64 - 16#64 = ptr
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show 16#64 + -16#64 = 0#64 by decide, BitVec.add_zero]
    have plus8 : ptr + 8 = loan.base + BitVec.ofNat 64 (off + 8) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have plus16 : ptr + 16 = loan.base + BitVec.ofNat 64 (off + 16) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have plus24 : ptr + 24 = loan.base + BitVec.ofNat 64 (off + 24) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have limit : loan.base.toNat + loan.size ≤ 2^64 := valid
    have fits : off + 32 ≤ loan.size := by dsimp [off]; omega
    have pending : reg s 6 ≠ reg s 4 := by
      rw [cursor, first]
      intro eq
      have equal : BitVec.ofNat 64 (offset + 16 * (n+1)) = BitVec.ofNat 64 offset := by bv_omega
      have natEq := congrArg BitVec.toNat equal
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
        Nat.mod_eq_of_lt (show offset + 16 * (n+1) < 2^64 by omega)] at natEq
      omega
    have readStart : s.mem.canRead (reg s 6 - 16) 8 = true := by rw [address]; exact readable off 8 (by omega) (by omega)
    have readStop : s.mem.canRead (reg s 6 - 16 + 8) 8 = true := by rw [address, plus8]; exact readable (off + 8) 8 (by omega) (by omega)
    have writeStart : s.mem.canWrite (reg s 6 - 16 + 16) 8 = true := by rw [address, plus16]; exact writable (off + 16) 8 (by omega)
    have writeStop : s.mem.canWrite (reg s 6 - 16 + 24) 8 = true := by rw [address, plus24]; exact writable (off + 24) 8 (by omega)
    have appendCode : CodeApart base (reg s 6 - 16 + 16) 8 := by
      rw [address, plus16]
      exact code_apart_of_loans valid codeValid apart (off + 16) 8 (by omega)
    have appendCode2 : CodeApart base (reg s 6 - 16 + 24) 8 := by
      rw [address, plus24]
      exact code_apart_of_loans valid codeValid apart (off + 24) 8 (by omega)
    obtain ⟨u, front, step, headLen, headPC, headSP, headRun, headCursor, headRegs, headMem⟩ :=
      shift_backward_step base cont s image running pc separate pending readStart readStop
        writeStart writeStop appendCode appendCode2
    have uImage : HasImage base u.mem := by
      rw [headMem]
      exact image_write64 (image_write64 image appendCode _) appendCode2 _
    have uRead : rowAllows u.mem.canRead loan.base (offset + 16 * n) := by
      intro a width low h
      rw [headMem]
      exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ (readable a width low (by omega)))
    have uWrite : regionAllows u.mem.canWrite loan := by
      intro a width h
      simpa only [headMem, writable_write64] using writable a width h
    have uFirst : reg u 4 = loan.base + BitVec.ofNat 64 offset :=
      (headRegs _ (by decide) (by decide) (by decide)).trans first
    have uCursor : reg u 6 = loan.base + BitVec.ofNat 64 (offset + 16 * n) :=
      headCursor.trans address
    obtain ⟨t, tail, steps, tailLen, tailPC, tailSP, tailRun, tailCursor, tailRegs, tailWrite,
      tailImage, tailMem⟩ := ih u uImage headRun (headPC.trans pc) uRead uWrite (by omega) uFirst uCursor
    refine ⟨t, _, chain_append step steps, ?_, tailPC.trans headPC, tailSP.trans headSP,
      tailRun, tailCursor, fun r h6 h7 h8 => (tailRegs r h6 h7 h8).trans (headRegs r h6 h7 h8),
      tailWrite, tailImage, ?_⟩
    · rw [List.length_append, headLen, tailLen]
      omega
    · have ptrNat : BitVec.ofNat 64 edge = ptr := by
        rw [show edge = loan.base.toNat + off from rfl, BitVec.ofNat_add, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      have cmp : memoryBytes u.mem = fun a =>
          if edge + 16 ≤ a ∧ a < edge + 32 then memoryBytes s.mem (edge + (a - (edge + 16)))
          else memoryBytes s.mem a := by
        rw [headMem, address]
        have bytes := copy_slot_bytes s.mem edge (edge + 16) (by dsimp [edge]; omega) (by dsimp [edge]; omega)
        simpa only [BitVec.ofNat_add, ptrNat, Nat.add_assoc] using bytes
      have back := backwards_copy_compose (memoryBytes s.mem) (memoryBytes u.mem)
        (loan.base.toNat + offset) edge (by dsimp [edge, off]; omega) cmp
      have edgeEq : loan.base.toNat + offset + 16 * n = edge := by dsimp [edge, off]; omega
      have endEq : loan.base.toNat + offset + 16 * (n+1) = edge + 16 := by dsimp [edge, off]; omega
      rw [endEq, ← back, ← edgeEq]
      exact tailMem

set_option maxHeartbeats 2000000 in
/-- A bounded insertion from the selected slot shifts the suffix and commits its byte image. -/
theorem insert_from_gap (base cont : Word) (loan : Region) (offset n : Nat) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 160)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (offset + 16 * n)) (writable : regionAllows s.mem.canWrite loan)
    (room : offset + 16 * n + 16 ≤ loan.size) (offsetRows : 8 ≤ offset)
    (spare : reg s 3 ≠ reg s 6) (link : reg s 30 = cont)
    (header : reg s 0 = loan.base)
    (first : reg s 4 = loan.base + BitVec.ofNat 64 offset)
    (past : reg s 5 = loan.base + BitVec.ofNat 64 (offset + 16 * n)) :
    let start := loan.base.toNat + offset
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 11 + 8 * n ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofBitVec ((reg s 3 + 1).extractLsb' 0 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 1).toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 2).toNat).getD (a-start-8) 0
        else shiftBytes (memoryBytes s.mem) start (start + 16 * n) a := by
  obtain ⟨u, head, headSteps, headLen, headPC, headMem, headSP, headRun, headCount,
    headCursor, headRegs, _⟩ := insert_dispatch base cont s image running pc
      (disjoint_sites separate _ (by decide)) spare
  have uFirst := (headRegs 4 (by decide) (by decide)).trans first
  have uCursor := headCursor.trans past
  obtain ⟨v, middle, middleSteps, middleLen, middlePC, middleSP, middleRun, middleCursor,
    middleRegs, middleWrite, middleImage, middleMem⟩ := shift_backward_loop base cont loan offset n u
      (headMem.symm ▸ image) headRun headPC separate valid codeValid apart
      (headMem.symm ▸ readable) (headMem.symm ▸ writable) room offsetRows uFirst uCursor
  obtain ⟨w, branch, branchSteps, branchLen, branchPC, branchMem, branchSP, branchRun,
    branchRegs, _⟩ := shift_backward_exit base cont v middleImage middleRun (middlePC.trans headPC)
      (separate 176 (by decide)) (separate 180 (by decide)) middleCursor
  have unchanged (r : BitVec 5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
      reg w r = reg s r := (branchRegs r).trans ((middleRegs r h6 h7 h8).trans (headRegs r h3 h6))
  have newCount : reg w 3 = reg s 3 + 1 :=
    (branchRegs 3).trans ((middleRegs 3 (by decide) (by decide) (by decide)).trans headCount)
  have wLink := (unchanged 30 (by decide) (by decide) (by decide) (by decide)).trans link
  have wHeader := (unchanged 0 (by decide) (by decide) (by decide) (by decide)).trans header
  have wSlot := (unchanged 4 (by decide) (by decide) (by decide) (by decide)).trans first
  obtain ⟨t, tail, tailSteps, tailLen, tPC, outcome, tSP, tRun, tRegs, tBytes⟩ :=
    finalize_in_loan base cont w loan offset branchRun branchPC (disjoint_sites separate _ (by decide))
      wLink (branchMem.symm ▸ middleImage) valid codeValid apart (branchMem.symm ▸ middleWrite)
      (by omega) (by omega) wHeader wSlot
  refine ⟨t, _, chain_append headSteps (chain_append middleSteps (chain_append branchSteps tailSteps)),
    ?_, tPC, outcome, tSP.trans (branchSP.trans (middleSP.trans headSP)), tRun, ?_, ?_⟩
  · simp only [List.length_append, headLen, middleLen, branchLen, tailLen]
    omega
  · intro r hi
    exact (tRegs r (by bv_omega)).trans (unchanged r (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega))
  · rw [headMem] at middleMem
    rwa [newCount, unchanged 1 (by decide) (by decide) (by decide) (by decide),
      unchanged 2 (by decide) (by decide) (by decide) (by decide), branchMem, middleMem] at tBytes

/-- A legal request with space inserts a disjoint interval at its prefix index. -/
theorem insert_from_entry (base cont : Word) (s : State) (loan : Region) (n index : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n)
    (room : BitVec.ofNat 64 n < s.mem.read64 (reg s 1 + 16))
    (indexFits : index ≤ n)
    (earlier : ∀ i < index, let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1))
    (gap : let ptr := prefixPointer index (reg s 0 + 8)
      ptr = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∨
        (s.mem.canRead (ptr + 8) 8 = true ∧ s.mem.canRead ptr 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (ptr + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 ptr))
    (link : reg s 30 = cont)
    (loanValid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (8 + 16 * n)) (writable : regionAllows s.mem.canWrite loan)
    (offsetFits : 8 + 16 * n + 16 ≤ loan.size)
    (header : reg s 0 = loan.base) :
    let start := loan.base.toNat + (8 + 16 * index)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧
      trace.length ≤ 33 + 7 * index + 8 * (n - index) ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then
        UInt8.ofBitVec ((BitVec.ofNat 64 n + 1).extractLsb' 0 8)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (s.mem.read64 (reg s 1)).toNat).getD (a-start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (s.mem.read64 (reg s 1 + 8)).toNat).getD (a-start-8) 0
        else shiftBytes (memoryBytes s.mem) start (loan.base.toNat + (8 + 16 * n)) a := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rw [count]
    bv_omega
  obtain ⟨scan, front, enter, frontLength, scanPC, scanMem, scanSP, scanRun,
    argStart, argStop, scanCount, cursor, upper, cap, regs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead
      supported countFits ordered
  have scaled : BitVec.ofNat 64 n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mul_comm 16]
  rw [count] at scanCount
  rw [count, scaled] at upper
  have stepsEarlier (i : Nat) (hi : i < index) :
      let p := prefixPointer i (reg scan 4)
      p ≠ reg scan 5 ∧ scan.mem.canRead (p + 8) 8 = true ∧ scan.mem.read64 (p + 8) < reg scan 1 := by
    rw [cursor, upper, scanMem, argStart]
    exact earlier i hi
  obtain ⟨last, middle, skip, middleLength, lastPC, lastMem, lastSP, lastRun, lastPtr, lastRegs, _⟩ :=
    scan_skip_prefix base cont index scan (scanMem.symm ▸ image) scanRun scanPC
      (disjoint_sites separate _ (by decide)) stepsEarlier
  have same (r : BitVec 5) (h4 : r ≠ 4#5) (h8 : r ≠ 8#5) : reg last r = reg scan r :=
    lastRegs r h4 h8
  have ptr : reg last 4 = prefixPointer index (reg s 0 + 8) := by
    rw [lastPtr, cursor, prefixPointer_add]
  have lastMemory := lastMem.trans scanMem
  have lastUpper := (same 5 (by decide) (by decide)).trans upper
  have lastStart := (same 1 (by decide) (by decide)).trans argStart
  have lastStop := (same 2 (by decide) (by decide)).trans argStop
  have gapLast : reg last 4 = reg last 5 ∨
      (last.mem.canRead (reg last 4 + 8) 8 = true ∧ last.mem.canRead (reg last 4) 8 = true ∧
        (reg last 1).toNat ≤ (last.mem.read64 (reg last 4 + 8)).toNat ∧
        reg last 2 < last.mem.read64 (reg last 4)) := by
    rw [ptr, lastUpper, lastMemory, lastStart, lastStop]
    exact gap
  obtain ⟨atGap, find, throughGap, gapLength, gapPC, gapMem, gapSP, gapRun, gapRegs⟩ :=
    scan_gap_dispatch base cont last (lastMemory.symm ▸ image) lastRun (lastPC.trans scanPC)
      separate gapLast
  have gapMemory := gapMem.trans lastMemory
  have keep (r : BitVec 5) (h4 : r ≠ 4#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
      reg atGap r = reg scan r := (gapRegs r h7 h8).trans (same r h4 h8)
  have gapHeader : reg atGap 0 = loan.base := (keep 0 (by decide) (by decide) (by decide)).trans
    ((regs _ (Or.inl rfl)).trans header)
  have gapLink : reg atGap 30 = cont := (keep 30 (by decide) (by decide) (by decide)).trans
    ((regs _ (Or.inr (by decide))).trans link)
  have gapFirst : reg atGap 4 = loan.base + BitVec.ofNat 64 (8 + 16 * index) := by
    rw [gapRegs _ (by decide) (by decide), ptr, prefixPointer_add, header, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have rest : 8 + 16 * index + 16 * (n - index) = 8 + 16 * n := by omega
  have gapPast : reg atGap 5 = loan.base + BitVec.ofNat 64 (8 + 16 * index + 16 * (n - index)) := by
    rw [gapRegs _ (by decide) (by decide), lastUpper, header, BitVec.add_assoc, rest, BitVec.ofNat_add]
    rfl
  have gapRoom : reg atGap 3 ≠ reg atGap 6 := by
    rw [keep 3 (by decide) (by decide) (by decide), keep 6 (by decide) (by decide) (by decide),
      scanCount, cap]
    bv_omega
  obtain ⟨t, tail, insert, tailLength, exit, ok, sp, live, exitRegs, finalMem⟩ :=
    insert_from_gap base cont loan (8 + 16 * index) (n - index) atGap (gapMemory.symm ▸ image)
      gapRun gapPC separate loanValid codeValid apart (by rw [rest, gapMemory]; exact readable)
      (gapMemory.symm ▸ writable) (by rw [rest]; exact offsetFits) (by omega)
      gapRoom gapLink gapHeader gapFirst gapPast
  refine ⟨t, _, chain_append enter (chain_append skip (chain_append throughGap insert)),
    ?_, exit, ok, sp.trans (gapSP.trans (lastSP.trans scanSP)), live, ?_, ?_⟩
  · simp only [List.length_append, frontLength, middleLength, tailLength]
    split <;> omega
  · intro r high
    exact (exitRegs r high).trans ((keep r (by bv_omega) (by bv_omega) (by bv_omega)).trans
      (regs r (Or.inr (by bv_omega))))
  · have endSlot : loan.base.toNat + (8 + 16 * index) + 16 * (n - index) =
        loan.base.toNat + (8 + 16 * n) := by omega
    rwa [keep 3 (by decide) (by decide) (by decide), keep 1 (by decide) (by decide) (by decide),
      keep 2 (by decide) (by decide) (by decide), scanCount, argStart, argStop, gapMemory, endSlot] at finalMem

private def selectStart : Instr := .condSelect .W64 .CSEL (.gpr 1) (.gpr 7) (.gpr 1) .CC
private def selectStop : Instr := .condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI
private def startOverlapScan : Instr := .addSubImm .W64 .ADD (.gpr 6) (.gpr 4) 16 false

private theorem flagsLower (a b : Word) : (!(compareFlags a b).c) = decide (a < b) := by
  rw [compareCarry]
  by_cases h : b.toNat ≤ a.toNat
  · have no : ¬ a < b := by bv_omega
    simp [h, no]
  · have yes : a < b := by bv_omega
    simp [h, yes]

set_option maxHeartbeats 2300000 in
/-- The first overlapping entry extends both incoming endpoints and starts the merge scan. -/
theorem init_overlap (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 96)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont) :
    let first := if reg s 7 < reg s 1 then reg s 7 else reg s 1
    let last := if reg s 2 < reg s 8 then reg s 8 else reg s 2
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 5 ∧
      t.pc = base + 116 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 1 = first ∧ reg t 2 = last ∧ reg t 6 = reg s 4 + 16 ∧
      (∀ r : BitVec 5, r ≠ 1#5 → r ≠ 2#5 → r ≠ 6#5 → reg t r = reg s r) := by
  let first := if reg s 7#5 < reg s 1#5 then reg s 7#5 else reg s 1#5
  let last := if reg s 2#5 < reg s 8#5 then reg s 8#5 else reg s 2#5
  let cmpA := (s.setPState (compareFlags (reg s 7#5) (reg s 1#5))).advancePC
  let setA := (cmpA.writeReg64 (.gpr 1) first).advancePC
  let cmpB := (setA.setPState (compareFlags (reg s 8#5) (reg s 2#5))).advancePC
  let setB := (cmpB.writeReg64 (.gpr 2) last).advancePC
  let ready := (setB.writeReg64 (.gpr 6) (reg s 4#5 + 16)).advancePC
  have pc25 : cmpA.pc = base + 100 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc26 : setA.pc = base + 104 := by
    change cmpA.pc + 4 = _
    rw [pc25, BitVec.add_assoc]
    rfl
  have pc27 : cmpB.pc = base + 108 := by
    change setA.pc + 4 = _
    rw [pc26, BitVec.add_assoc]
    rfl
  have pc28 : setB.pc = base + 112 := by
    change cmpB.pc + 4 = _
    rw [pc27, BitVec.add_assoc]
    rfl
  have pc29 : ready.pc = base + 116 := by
    change setB.pc + 4 = _
    rw [pc28, BitVec.add_assoc]
    rfl
  have low : (program base).evalInst selectStart cmpA = setA := by
    change (cmpA.writeReg64 (.gpr 1)
      (if !(compareFlags (reg s 7#5) (reg s 1#5)).c then reg s 7#5 else reg s 1#5)).advancePC = _
    rw [flagsLower]
    by_cases h : reg s 7#5 < reg s 1#5 <;> simp [h, setA, first]
  have second (r : BitVec 5) (h : r ≠ 1#5) : reg setA r = reg s r := by
    simp [setA, cmpA, reg, State.advancePC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, h]
  have cmpEnd : (program base).evalInst (compare 8 2) setA = cmpB := by
    rw [compareRegs, second 8 (by decide), second 2 (by decide)]
    rfl
  have high : (program base).evalInst selectStop cmpB = setB := by
    change (cmpB.writeReg64 (.gpr 2)
      (if (compareFlags (reg s 8#5) (reg s 2#5)).c && !(compareFlags (reg s 8#5) (reg s 2#5)).z
        then reg s 8#5 else reg s 2#5)).advancePC = _
    rw [flagsHigher]
    by_cases h : reg s 2#5 < reg s 8#5 <;> simp [h, setB, last]
  have update : (program base).evalInst startOverlapScan setB = ready := by
    change (setB.writeReg64 (.gpr 6) (AddWithCarry64 (reg s 4#5) 16 false).1).advancePC = _
    rw [addCarry]
  have step24 := at_step (site := ⟨24, by decide⟩) (inst := compare 7 1) image pc
    running (pc.symm ▸ separate 96 (by decide)) (by decide +kernel)
  rw [compareRegs] at step24
  have step25 := at_step (site := ⟨25, by decide⟩) (inst := selectStart) (s := cmpA) image
    pc25 running (pc25.symm ▸ separate 100 (by decide)) (by decide +kernel)
  rw [low] at step25
  have step26 := at_step (site := ⟨26, by decide⟩) (inst := compare 8 2) (s := setA) image
    pc26 running (pc26.symm ▸ separate 104 (by decide)) (by decide +kernel)
  rw [cmpEnd] at step26
  have step27 := at_step (site := ⟨27, by decide⟩) (inst := selectStop) (s := cmpB) image
    pc27 running (pc27.symm ▸ separate 108 (by decide)) (by decide +kernel)
  rw [high] at step27
  have step28 := at_step (site := ⟨28, by decide⟩) (inst := startOverlapScan) (s := setB) image
    pc28 running (pc28.symm ▸ separate 112 (by decide)) (by decide +kernel)
  rw [update] at step28
  refine ⟨ready, _, .next step24 (.next step25 (.next step26 (.next step27 (.next step28 (.nil ready))))),
    rfl, pc29, rfl, rfl, running, ?_, ?_, ?_, ?_⟩
  · simp [ready, setB, cmpB, setA, first, reg, State.advancePC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [ready, setB, last, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [ready, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro r h1 h2 h6
    simp [ready, setB, cmpB, setA, cmpA, reg, State.advancePC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, h1, h2, h6]

private theorem overlap_read (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 116)
    (separate : ∀ offset ∈ ([116, 120, 124, 128] : List Word), base + offset ≠ cont)
    (inList : reg s 6 ≠ reg s 5)
    (readable : s.mem.canRead (reg s 6) 8 = true) :
    let endpoint := s.mem.read64 (reg s 6)
    let checked := (s.setPState (compareFlags (reg s 6) (reg s 5))).advancePC
    let room := checked.advancePC
    let loaded := (room.writeReg64 (.gpr 7) endpoint).advancePC
    let compared := (loaded.setPState (compareFlags endpoint (reg s 2))).advancePC
    compared.pc = base + 132 ∧
      Chain (locatedTransition base cont) s
        [observe (compare 6 5) s, observe noShift checked, observe loadShiftStart room,
          observe (compare 7 2) loaded] compared := by
  let checked := (s.setPState (compareFlags (reg s 6) (reg s 5))).advancePC
  let room := checked.advancePC
  let endpoint := s.mem.read64 (reg s 6)
  let loaded := (room.writeReg64 (.gpr 7) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 2))).advancePC
  have at30 : checked.pc = base + 120 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have at31 : room.pc = base + 124 := by
    change checked.pc + 4 = _
    rw [at30, BitVec.add_assoc]
    rfl
  have at32 : loaded.pc = base + 128 := by
    change room.pc + 4 = _
    rw [at31, BitVec.add_assoc]
    rfl
  have at33 : compared.pc = base + 132 := by
    change loaded.pc + 4 = _
    rw [at32, BitVec.add_assoc]
    rfl
  have endEq : (program base).evalInst noShift checked = room := by
    change (if (compareFlags (reg s 6) (reg s 5)).z then checked.setPC (checked.pc + 152)
      else checked.advancePC) = _
    rw [compareZero]
    have h : reg s 6#5 ≠ reg s 5#5 := inList
    simp [h, room]
  have loadEq : (program base).evalInst loadShiftStart room = loaded := by
    have allowed : room.mem.canRead (room.readReg64 (.gpr 6#5)) 8 = true := readable
    simp [loadShiftStart, loaded, endpoint, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      reg, allowed]
    rfl
  have value8 : reg loaded 7 = endpoint := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have value1 : reg loaded 2 = reg s 2 := by
    simp [loaded, room, checked, reg, State.advancePC, State.readReg64, State.writeReg64,
      State.setPState, RegFile.read, RegFile.write]
  have compareEq : (program base).evalInst (compare 7 2) loaded = compared := by
    rw [compareRegs, value8, value1]
  have step29 := at_step (site := ⟨29, by decide⟩) (inst := compare 6 5) image
    pc running (by rw [pc]; exact separate 116 (by decide)) (by decide +kernel)
  rw [compareRegs] at step29
  have step30 := at_step (site := ⟨30, by decide⟩) (inst := noShift) (s := checked) image
    at30 running (by rw [at30]; exact separate 120 (by decide)) (by decide +kernel)
  rw [endEq] at step30
  have step31 := at_step (site := ⟨31, by decide⟩) (inst := loadShiftStart) (s := room) image
    at31 running (by rw [at31]; exact separate 124 (by decide)) (by decide +kernel)
  rw [loadEq] at step31
  have step32 := at_step (site := ⟨32, by decide⟩) (inst := compare 7 2) (s := loaded) image
    at32 running (by rw [at32]; exact separate 128 (by decide)) (by decide +kernel)
  rw [compareEq] at step32
  exact ⟨at33, .next step29 (.next step30 (.next step31 (.next step32 (.nil compared))))⟩

private def stopOverlap : Instr := .bCond .HI 140

/-- An overlap scan at the upper pointer begins compaction without reading memory. -/
theorem overlap_end (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 116)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (done : reg s 6 = reg s 5) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 2 ∧
      t.pc = base + 272 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, reg t r = reg s r) := by
  let checked := (s.setPState (compareFlags (reg s 6) (reg s 5))).advancePC
  let final := checked.setPC (base + 272)
  have at30 : checked.pc = base + 120 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have eval : (program base).evalInst noShift checked = final := by
    change (if (compareFlags (reg s 6) (reg s 5)).z then checked.setPC (checked.pc + 152)
      else checked.advancePC) = _
    rw [compareZero, done, at30]
    simp [final, BitVec.add_assoc]
  have cmp := at_step (site := ⟨29, by decide⟩) (inst := compare 6 5) image
    pc running (pc.symm ▸ separate 116 (by decide)) (by decide +kernel)
  rw [compareRegs] at cmp
  have branch := at_step (site := ⟨30, by decide⟩) (inst := noShift) (s := checked) image
    at30 running (at30.symm ▸ separate 120 (by decide)) (by decide +kernel)
  rw [eval] at branch
  exact ⟨final, _, .next cmp (.next branch (.nil final)), rfl, rfl, rfl, rfl, running, fun _ => rfl⟩

/-- The merge scan tests the next start against the current unsigned right endpoint. -/
theorem overlap_test (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 116)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (inList : reg s 6 ≠ reg s 5) (readable : s.mem.canRead (reg s 6) 8 = true) :
    let endpoint := s.mem.read64 (reg s 6)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 5 ∧
      t.pc = (if reg s 2 < endpoint then base + 272 else base + 136) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 7#5 → reg t r = reg s r) ∧ reg t 7 = endpoint := by
  let endpoint := s.mem.read64 (reg s 6)
  let checked := (s.setPState (compareFlags (reg s 6) (reg s 5))).advancePC
  let room := checked.advancePC
  let loaded := (room.writeReg64 (.gpr 7) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 2))).advancePC
  let final := compared.setPC (if reg s 2#5 < endpoint then base + 272 else base + 136)
  obtain ⟨at33, path⟩ := overlap_read base cont s image running pc
    (disjoint_sites separate _ (by decide)) inList readable
  change compared.pc = base + 132 at at33
  change Chain (locatedTransition base cont) s
    [observe (compare 6 5) s, observe noShift checked, observe loadShiftStart room,
      observe (compare 7 2) loaded] compared at path
  have eval : (program base).evalInst stopOverlap compared = final := by
    change (if (compareFlags endpoint (reg s 2#5)).c && !(compareFlags endpoint (reg s 2#5)).z
      then compared.setPC (compared.pc + 140) else compared.advancePC) = _
    rw [flagsHigher]
    by_cases h : reg s 2#5 < endpoint <;>
      simp [final, h, at33, State.advancePC, State.setPC, BitVec.add_assoc]
  have branch := at_step (site := ⟨33, by decide⟩) (inst := stopOverlap) (s := compared) image
    at33 running (at33.symm ▸ separate 132 (by decide)) (by decide +kernel)
  rw [eval] at branch
  refine ⟨final, _, chain_append path (.next branch (.nil final)), rfl, rfl, rfl, rfl, running, ?_, ?_⟩
  · intro r h
    simp [final, compared, loaded, room, checked, reg, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h]
  · simp [final, compared, loaded, endpoint, reg, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

private def advanceOverlap : Instr := .addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 16 false
private def reduceOverlapCount : Instr := .addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false
private def loopOverlap : Instr := .b (-40)

set_option maxHeartbeats 2500000 in
/-- A touching entry extends the current endpoint and removes one slot from the final count. -/
theorem overlap_accept (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 136)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (readable : s.mem.canRead (reg s 6 + 8) 8 = true) :
    let endpoint := s.mem.read64 (reg s 6 + 8)
    let stop := if reg s 2 < endpoint then endpoint else reg s 2
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 6 ∧
      t.pc = base + 116 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 2 = stop ∧ reg t 3 = reg s 3 - 1 ∧ reg t 6 = reg s 6 + 16 ∧
      (∀ r : BitVec 5, r ≠ 2#5 → r ≠ 3#5 → r ≠ 6#5 → r ≠ 8#5 → reg t r = reg s r) := by
  let endpoint := s.mem.read64 (reg s 6#5 + 8#64)
  let stop := if reg s 2#5 < endpoint then endpoint else reg s 2#5
  let loaded := (s.writeReg64 (.gpr 8) endpoint).advancePC
  let compared := (loaded.setPState (compareFlags endpoint (reg s 2#5))).advancePC
  let selected := (compared.writeReg64 (.gpr 2) stop).advancePC
  let advanced := (selected.writeReg64 (.gpr 6) (reg s 6#5 + 16#64)).advancePC
  let decreased := (advanced.writeReg64 (.gpr 3) (reg s 3#5 - 1#64)).advancePC
  let final := decreased.setPC (base + 116)
  have pc35 : loaded.pc = base + 140 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc36 : compared.pc = base + 144 := by
    change loaded.pc + 4 = _
    rw [pc35, BitVec.add_assoc]
    rfl
  have pc37 : selected.pc = base + 148 := by
    change compared.pc + 4 = _
    rw [pc36, BitVec.add_assoc]
    rfl
  have pc38 : advanced.pc = base + 152 := by
    change selected.pc + 4 = _
    rw [pc37, BitVec.add_assoc]
    rfl
  have pc39 : decreased.pc = base + 156 := by
    change advanced.pc + 4 = _
    rw [pc38, BitVec.add_assoc]
    rfl
  have load : (program base).evalInst loadShiftStop s = loaded := by
    have allowed : s.mem.canRead (s.readReg64 (.gpr 6#5) + 8#64) 8 = true := readable
    simp [loadShiftStop, loaded, endpoint, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
      reg, allowed]
  have value : reg loaded 8#5 = endpoint := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have oldStop : reg loaded 2#5 = reg s 2#5 := by
    simp [loaded, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have cmp : (program base).evalInst (compare 8 2) loaded = compared := by
    rw [compareRegs]
    change (loaded.setPState (compareFlags (reg loaded 8#5) (reg loaded 2#5))).advancePC = _
    rw [value, oldStop]
  have select : (program base).evalInst selectStop compared = selected := by
    change (compared.writeReg64 (.gpr 2)
      (if (compareFlags endpoint (reg s 2#5)).c && !(compareFlags endpoint (reg s 2#5)).z
        then endpoint else reg s 2#5)).advancePC = _
    rw [flagsHigher]
    by_cases h : reg s 2#5 < endpoint <;> simp [selected, stop, h]
  have pointer : (program base).evalInst advanceOverlap selected = advanced := by
    change (selected.writeReg64 (.gpr 6) (AddWithCarry64 (reg s 6#5) 16#64 false).1).advancePC = _
    rw [addCarry]
  have count : (program base).evalInst reduceOverlapCount advanced = decreased := by
    change (advanced.writeReg64 (.gpr 3) (AddWithCarry64 (reg s 3#5) (~~~(1 : Word)) true).1).advancePC = _
    rw [subtractCarry]
    rfl
  have loop : (program base).evalInst loopOverlap decreased = final := by
    change decreased.setPC (decreased.pc + BitVec.ofInt 64 (-40)) = _
    rw [pc39, BitVec.add_assoc]
    rfl
  have step34 := at_step (site := ⟨34, by decide⟩) (inst := loadShiftStop) image pc
    running (pc.symm ▸ separate 136 (by decide)) (by decide +kernel)
  rw [load] at step34
  have step35 := at_step (site := ⟨35, by decide⟩) (inst := compare 8 2) (s := loaded) image
    pc35 running (pc35.symm ▸ separate 140 (by decide)) (by decide +kernel)
  rw [cmp] at step35
  have step36 := at_step (site := ⟨36, by decide⟩) (inst := selectStop) (s := compared) image
    pc36 running (pc36.symm ▸ separate 144 (by decide)) (by decide +kernel)
  rw [select] at step36
  have step37 := at_step (site := ⟨37, by decide⟩) (inst := advanceOverlap) (s := selected) image
    pc37 running (pc37.symm ▸ separate 148 (by decide)) (by decide +kernel)
  rw [pointer] at step37
  have step38 := at_step (site := ⟨38, by decide⟩) (inst := reduceOverlapCount) (s := advanced) image
    pc38 running (pc38.symm ▸ separate 152 (by decide)) (by decide +kernel)
  rw [count] at step38
  have step39 := at_step (site := ⟨39, by decide⟩) (inst := loopOverlap) (s := decreased) image
    pc39 running (pc39.symm ▸ separate 156 (by decide)) (by decide +kernel)
  rw [loop] at step39
  refine ⟨final, _, .next step34 (.next step35 (.next step36 (.next step37 (.next step38
    (.next step39 (.nil final)))))), rfl, rfl, rfl, rfl, running, ?_, ?_, ?_, ?_⟩
  · simp [final, decreased, advanced, selected, stop, endpoint, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [final, decreased, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [final, decreased, advanced, reg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro r h2 h3 h6 h8
    simp [final, decreased, advanced, selected, compared, loaded, reg,
      State.advancePC, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, h2, h3, h6, h8]

private def startCopy : Instr := .addSubImm .W64 .ADD (.gpr 7) (.gpr 4) 16 false
private def skipCopy : Instr := .bCond .EQ 52
private def endCopy : Instr := .bCond .EQ 44
private def chooseCopy : Instr := .bCond .NE 8

/-- The forward copy is skipped when one active slot is replaced by one slot. -/
theorem compact_dispatch (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 272)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont) :
    let target := reg s 4 + 16
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 3 ∧
      t.pc = (if target = reg s 6 then base + 332 else base + 284) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 7 = target ∧
      (∀ r : BitVec 5, r ≠ 7#5 → reg t r = reg s r) := by
  let target := reg s 4#5 + 16#64
  let assigned := (s.writeReg64 (.gpr 7) target).advancePC
  let checked := (assigned.setPState (compareFlags target (reg s 6#5))).advancePC
  let final := checked.setPC (if target = reg s 6#5 then base + 332 else base + 284)
  have pc69 : assigned.pc = base + 276 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc70 : checked.pc = base + 280 := by
    change assigned.pc + 4 = _
    rw [pc69, BitVec.add_assoc]
    rfl
  have initial : (program base).evalInst startCopy s = assigned := by
    change (s.writeReg64 (.gpr 7) (AddWithCarry64 (reg s 4#5) 16#64 false).1).advancePC = _
    rw [addCarry]
  have check : (program base).evalInst (compare 7 6) assigned = checked := by
    have value : reg assigned 7#5 = target := by
      simp [assigned, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have original : reg assigned 6#5 = reg s 6#5 := by
      simp [assigned, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    rw [compareRegs]
    change (assigned.setPState (compareFlags (reg assigned 7#5) (reg assigned 6#5))).advancePC = _
    rw [value, original]
  have eval : (program base).evalInst skipCopy checked = final := by
    change (if (compareFlags target (reg s 6#5)).z then checked.setPC (checked.pc + 52)
      else checked.advancePC) = _
    rw [compareZero]
    by_cases h : target = reg s 6#5 <;>
      simp [final, h, pc70, State.advancePC, State.setPC, BitVec.add_assoc]
  have step68 := at_step (site := ⟨68, by decide⟩) (inst := startCopy) image pc
    running (pc.symm ▸ separate 272 (by decide)) (by decide +kernel)
  rw [initial] at step68
  have step69 := at_step (site := ⟨69, by decide⟩) (inst := compare 7 6) (s := assigned) image
    pc69 running (pc69.symm ▸ separate 276 (by decide)) (by decide +kernel)
  rw [check] at step69
  have step70 := at_step (site := ⟨70, by decide⟩) (inst := skipCopy) (s := checked) image
    pc70 running (pc70.symm ▸ separate 280 (by decide)) (by decide +kernel)
  rw [eval] at step70
  refine ⟨final, _, .next step68 (.next step69 (.next step70 (.nil final))), rfl, rfl,
    rfl, rfl, running, ?_, ?_⟩
  · simp [final, checked, assigned, target, reg, State.advancePC, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · intro r h
    simp [final, checked, assigned, reg, State.advancePC, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h]

/-- A compaction loop with no remaining destination reaches the final stores. -/
theorem compact_end (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 284)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (done : reg s 7 = reg s 5) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 2 ∧
      t.pc = base + 332 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, reg t r = reg s r) := by
  let checked := (s.setPState (compareFlags (reg s 7) (reg s 5))).advancePC
  let final := checked.setPC (base + 332)
  have at72 : checked.pc = base + 288 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have eval : (program base).evalInst endCopy checked = final := by
    change (if (compareFlags (reg s 7) (reg s 5)).z then checked.setPC (checked.pc + 44)
      else checked.advancePC) = _
    rw [compareZero, done, at72]
    simp [final, BitVec.add_assoc]
  have cmp := at_step (site := ⟨71, by decide⟩) (inst := compare 7 5) image
    pc running (pc.symm ▸ separate 284 (by decide)) (by decide +kernel)
  rw [compareRegs] at cmp
  have branch := at_step (site := ⟨72, by decide⟩) (inst := endCopy) (s := checked) image
    at72 running (at72.symm ▸ separate 288 (by decide)) (by decide +kernel)
  rw [eval] at branch
  exact ⟨final, _, .next cmp (.next branch (.nil final)), rfl, rfl, rfl, rfl, running, fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
/-- Compaction reuses the old last entry once the source cursor reaches the upper pointer. -/
theorem compact_choose (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 284)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (pending : reg s 7 ≠ reg s 5) :
    let source := if reg s 6 = reg s 5 then reg s 6 - 16 else reg s 6
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 5 ∧
      t.pc = base + 304 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 6 = source ∧ (∀ r : BitVec 5, r ≠ 6#5 → reg t r = reg s r) := by
  let atEnd := reg s 6#5 = reg s 5#5
  let checked := (s.setPState (compareFlags (reg s 7#5) (reg s 5#5))).advancePC
  let more := checked.advancePC
  let sourceChecked := (more.setPState (compareFlags (reg s 6#5) (reg s 5#5))).advancePC
  let both := sourceChecked.advancePC
  let stepBack := (both.writeReg64 (.gpr 6) (reg s 6#5 - 16#64)).advancePC
  let direct := sourceChecked.setPC (base + 304)
  have pc72 : checked.pc = base + 288 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc73 : more.pc = base + 292 := by
    change checked.pc + 4 = _
    rw [pc72, BitVec.add_assoc]
    rfl
  have pc74 : sourceChecked.pc = base + 296 := by
    change more.pc + 4 = _
    rw [pc73, BitVec.add_assoc]
    rfl
  have cmp := at_step (site := ⟨71, by decide⟩) (inst := compare 7 5) image
    pc running (pc.symm ▸ separate 284 (by decide)) (by decide +kernel)
  rw [compareRegs] at cmp
  have moreEq : (program base).evalInst endCopy checked = more := by
    change (if (compareFlags (reg s 7#5) (reg s 5#5)).z then checked.setPC (checked.pc + 44)
      else checked.advancePC) = _
    rw [compareZero]
    simp [show reg s 7#5 ≠ reg s 5#5 from pending, more]
  have branch := at_step (site := ⟨72, by decide⟩) (inst := endCopy) (s := checked) image
    pc72 running (pc72.symm ▸ separate 288 (by decide)) (by decide +kernel)
  rw [moreEq] at branch
  have nextCmp := at_step (site := ⟨73, by decide⟩) (inst := compare 6 5) (s := more) image
    pc73 running (pc73.symm ▸ separate 292 (by decide)) (by decide +kernel)
  rw [compareRegs] at nextCmp
  have branchCopy := at_step (site := ⟨74, by decide⟩) (inst := chooseCopy) (s := sourceChecked) image
    pc74 running (pc74.symm ▸ separate 296 (by decide)) (by decide +kernel)
  by_cases endCursor : reg s 6#5 = reg s 5#5
  · have eval : (program base).evalInst chooseCopy sourceChecked = both := by
      change (if !(compareFlags (reg s 6#5) (reg s 5#5)).z
        then sourceChecked.setPC (sourceChecked.pc + 8) else sourceChecked.advancePC) = _
      rw [compareZero]
      simp [endCursor, both]
    rw [eval] at branchCopy
    have pc75 : both.pc = base + 300 := by
      change sourceChecked.pc + 4 = _
      rw [pc74, BitVec.add_assoc]
      rfl
    have pc76 : stepBack.pc = base + 304 := by
      change both.pc + 4 = _
      rw [pc75, BitVec.add_assoc]
      rfl
    have back : (program base).evalInst lowerShiftPointer both = stepBack := by
      change (both.writeReg64 (.gpr 6) (AddWithCarry64 (reg s 6#5) (~~~(16 : Word)) true).1).advancePC = _
      rw [subtractCarry]
      rfl
    have last := at_step (site := ⟨75, by decide⟩) (inst := lowerShiftPointer) (s := both) image
      pc75 running (pc75.symm ▸ separate 300 (by decide)) (by decide +kernel)
    rw [back] at last
    refine ⟨stepBack, _, .next cmp (.next branch (.next nextCmp (.next branchCopy (.next last (.nil stepBack))))),
      Nat.le_refl 5, pc76, rfl, rfl, running, ?_, ?_⟩
    · change reg stepBack 6#5 = (if reg s 6#5 = reg s 5#5 then reg s 6#5 - 16#64 else reg s 6#5)
      rw [if_pos endCursor]
      simp [stepBack, reg, State.advancePC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    · intro r h
      simp [stepBack, both, sourceChecked, more, checked, reg, State.advancePC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, h]
  · have eval : (program base).evalInst chooseCopy sourceChecked = direct := by
      change (if !(compareFlags (reg s 6#5) (reg s 5#5)).z
        then sourceChecked.setPC (sourceChecked.pc + 8) else sourceChecked.advancePC) = _
      rw [compareZero]
      simp [endCursor, direct, pc74, BitVec.add_assoc]
    rw [eval] at branchCopy
    refine ⟨direct, _, .next cmp (.next branch (.next nextCmp (.next branchCopy (.nil direct)))),
      (show 4 ≤ 5 by decide), rfl, rfl, rfl, running, ?_, fun _ _ => rfl⟩
    change reg direct 6#5 = (if reg s 6#5 = reg s 5#5 then reg s 6#5 - 16#64 else reg s 6#5)
    rw [if_neg endCursor]
    simp [direct, sourceChecked, more, checked, reg, State.advancePC, State.setPState,
      State.setPC, State.readReg64]

private def copyReadStart : Instr := .ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 0)
private def copyStoreStart : Instr := .str .X64 (.gpr 8) (.Offset (.gpr 7) 0)
private def copyStoreStop : Instr := .str .X64 (.gpr 8) (.Offset (.gpr 7) 8)
private def advanceCopy : Instr := .addSubImm .W64 .ADD (.gpr 7) (.gpr 7) 16 false
private def loopCopy : Instr := .b (-44)

set_option maxHeartbeats 3500000 in
/-- The forward copy transfers a full slot and advances both cursors. -/
theorem compact_copy (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 304)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (readStart : s.mem.canRead (reg s 6) 8 = true)
    (readStop : s.mem.canRead (reg s 6 + 8) 8 = true)
    (writeStart : s.mem.canWrite (reg s 7) 8 = true)
    (writeStop : s.mem.canWrite (reg s 7 + 8) 8 = true)
    (apartStart : CodeApart base (reg s 7) 8)
    (apartStop : CodeApart base (reg s 7 + 8) 8)
    (noAlias : let written := s.mem.write64 (reg s 7) (s.mem.read64 (reg s 6))
      written.read64 (reg s 6 + 8) = s.mem.read64 (reg s 6 + 8)) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 7 ∧
      t.pc = base + 284 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 6 = reg s 6 + 16 ∧ reg t 7 = reg s 7 + 16 ∧
      (∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      t.mem = (s.mem.write64 (reg s 7) (s.mem.read64 (reg s 6))).write64
        (reg s 7 + 8) (s.mem.read64 (reg s 6 + 8)) := by
  let start := s.mem.read64 (reg s 6)
  let stop := s.mem.read64 (reg s 6 + 8)
  let m1 := s.mem.write64 (reg s 7) start
  let m2 := m1.write64 (reg s 7 + 8) stop
  let loadA := (s.writeReg64 (.gpr 8) start).advancePC
  let storeA := (loadA.setMem m1).advancePC
  let loadB := (storeA.writeReg64 (.gpr 8) stop).advancePC
  let storeB := (loadB.setMem m2).advancePC
  let stepSource := (storeB.writeReg64 (.gpr 6) (reg s 6 + 16)).advancePC
  let stepTarget := (stepSource.writeReg64 (.gpr 7) (reg s 7 + 16)).advancePC
  let final := stepTarget.setPC (base + 284)
  have pc77 : loadA.pc = base + 308 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc78 : storeA.pc = base + 312 := by
    change loadA.pc + 4 = _
    rw [pc77, BitVec.add_assoc]
    rfl
  have pc79 : loadB.pc = base + 316 := by
    change storeA.pc + 4 = _
    rw [pc78, BitVec.add_assoc]
    rfl
  have pc80 : storeB.pc = base + 320 := by
    change loadB.pc + 4 = _
    rw [pc79, BitVec.add_assoc]
    rfl
  have pc81 : stepSource.pc = base + 324 := by
    change storeB.pc + 4 = _
    rw [pc80, BitVec.add_assoc]
    rfl
  have pc82 : stepTarget.pc = base + 328 := by
    change stepSource.pc + 4 = _
    rw [pc81, BitVec.add_assoc]
    rfl
  have readA : (program base).evalInst copyReadStart s = loadA := by
    have allowed : s.mem.canRead (s.readReg64 (.gpr 6#5)) 8 = true := readStart
    simp [copyReadStart, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg, allowed] <;> rfl
  have updateA : (program base).evalInst copyStoreStart loadA = storeA := by
    have address : loadA.readReg64 (.gpr 7#5) = reg s 7#5 := by
      simp [loadA, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have value : loadA.readReg64 (.gpr 8#5) = start := by
      simp [loadA, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have allowed : loadA.mem.canWrite (reg s 7#5) 8 = true := writeStart
    simp [copyStoreStart, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, address, value, allowed] <;> rfl
  have readB : (program base).evalInst loadShiftStop storeA = loadB := by
    have address : storeA.readReg64 (.gpr 6#5) = reg s 6#5 := by
      simp [storeA, loadA, reg, State.advancePC, State.setMem, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    have allowed : storeA.mem.canRead (reg s 6#5 + 8#64) 8 = true :=
      readable_write64 _ _ _ _ _ readStop
    have loaded : storeA.mem.read64 (reg s 6#5 + 8#64) = stop := noAlias
    simp [loadShiftStop, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg, address, allowed, loaded] <;> rfl
  have updateB : (program base).evalInst copyStoreStop loadB = storeB := by
    have address : loadB.readReg64 (.gpr 7#5) = reg s 7#5 := by
      simp [loadB, storeA, loadA, reg, State.advancePC, State.setMem, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    have value : loadB.readReg64 (.gpr 8#5) = stop := by
      simp [loadB, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have allowed : loadB.mem.canWrite (reg s 7#5 + 8#64) 8 = true := by
      change (s.mem.write64 (reg s 7) start).canWrite (reg s 7 + 8) 8 = true
      rwa [writable_write64]
    simp [copyStoreStop, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, address, value, allowed] <;> rfl
  have advanceS : (program base).evalInst advanceOverlap storeB = stepSource := by
    change (storeB.writeReg64 (.gpr 6) (AddWithCarry64 (reg s 6#5) 16#64 false).1).advancePC = _
    rw [addCarry]
    rfl
  have advanceT : (program base).evalInst advanceCopy stepSource = stepTarget := by
    change (stepSource.writeReg64 (.gpr 7) (AddWithCarry64 (reg s 7#5) 16#64 false).1).advancePC = _
    rw [addCarry]
    rfl
  have loop : (program base).evalInst loopCopy stepTarget = final := by
    change stepTarget.setPC (stepTarget.pc + BitVec.ofInt 64 (-44)) = _
    rw [pc82, BitVec.add_assoc]
    rfl
  have imageA : HasImage base m1 := image_write64 image apartStart start
  have imageB : HasImage base m2 := image_write64 imageA apartStop stop
  have step76 := at_step (site := ⟨76, by decide⟩) (inst := copyReadStart) image pc
    running (pc.symm ▸ separate 304 (by decide)) (by decide +kernel)
  rw [readA] at step76
  have step77 := at_step (site := ⟨77, by decide⟩) (inst := copyStoreStart) (s := loadA) image
    pc77 running (pc77.symm ▸ separate 308 (by decide)) (by decide +kernel)
  rw [updateA] at step77
  have step78 := at_step (site := ⟨78, by decide⟩) (inst := loadShiftStop) (s := storeA) imageA
    pc78 running (pc78.symm ▸ separate 312 (by decide)) (by decide +kernel)
  rw [readB] at step78
  have step79 := at_step (site := ⟨79, by decide⟩) (inst := copyStoreStop) (s := loadB) imageA
    pc79 running (pc79.symm ▸ separate 316 (by decide)) (by decide +kernel)
  rw [updateB] at step79
  have step80 := at_step (site := ⟨80, by decide⟩) (inst := advanceOverlap) (s := storeB) imageB
    pc80 running (pc80.symm ▸ separate 320 (by decide)) (by decide +kernel)
  rw [advanceS] at step80
  have step81 := at_step (site := ⟨81, by decide⟩) (inst := advanceCopy) (s := stepSource) imageB
    pc81 running (pc81.symm ▸ separate 324 (by decide)) (by decide +kernel)
  rw [advanceT] at step81
  have step82 := at_step (site := ⟨82, by decide⟩) (inst := loopCopy) (s := stepTarget) imageB
    pc82 running (pc82.symm ▸ separate 328 (by decide)) (by decide +kernel)
  rw [loop] at step82
  refine ⟨final, _, .next step76 (.next step77 (.next step78 (.next step79
    (.next step80 (.next step81 (.next step82 (.nil final))))))), rfl, rfl, rfl, running,
    ?_, ?_, ?_, rfl⟩
  · simp [final, stepTarget, stepSource, reg, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  · simp [final, stepTarget, reg, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  · intro r h6 h7 h8
    simp [final, stepTarget, stepSource, storeB, loadB, storeA, loadA, reg,
      State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, h6, h7, h8]

set_option maxHeartbeats 2500000 in
/-- A forward slot copy only touches the two selected loans within the list. -/
theorem compact_copy_in_loan (base cont : Word) (s : State) (loan : Region) (readLimit target source : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 304)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (readLimit)) (writable : regionAllows s.mem.canWrite loan)
    (sourceFits : source + 16 ≤ loan.size) (sourceRead : source + 16 ≤ readLimit)
    (sourceRows : 8 ≤ source) (targetFits : target ≤ source)
    (readPtr : reg s 6 = loan.base + BitVec.ofNat 64 source)
    (writePtr : reg s 7 = loan.base + BitVec.ofNat 64 target) :
    let srcAddr := loan.base.toNat + source
    let into := loan.base.toNat + target
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 7 ∧
      t.pc = base + 284 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 6 = loan.base + BitVec.ofNat 64 (source + 16) ∧
      reg t 7 = loan.base + BitVec.ofNat 64 (target + 16) ∧
      (∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      HasImage base t.mem ∧ rowAllows t.mem.canRead loan.base readLimit ∧ regionAllows t.mem.canWrite loan ∧
      memoryBytes t.mem = (fun a => if into ≤ a ∧ a < into + 16 then memoryBytes s.mem (srcAddr + (a - into))
        else memoryBytes s.mem a) := by
  have readPtr8 : reg s 6 + 8 = loan.base + BitVec.ofNat 64 (source + 8) := by
    rw [readPtr, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have writePtr8 : reg s 7 + 8 = loan.base + BitVec.ofNat 64 (target + 8) := by
    rw [writePtr, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have srcAddr : reg s 6 = BitVec.ofNat 64 (loan.base.toNat + source) := by
    rw [readPtr, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have into : reg s 7 = BitVec.ofNat 64 (loan.base.toNat + target) := by
    rw [writePtr, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have from8 : reg s 6 + 8 = BitVec.ofNat 64 (loan.base.toNat + source + 8) := by
    rw [BitVec.ofNat_add, ← srcAddr]
    rfl
  have into8 : reg s 7 + 8 = BitVec.ofNat 64 (loan.base.toNat + target + 8) := by
    rw [BitVec.ofNat_add, ← into]
    rfl
  have codeFirst : CodeApart base (reg s 7) 8 := writePtr.symm ▸
    code_apart_of_loans valid codeValid apart target 8 (by omega)
  have codeSecond : CodeApart base (reg s 7 + 8) 8 := writePtr8.symm ▸
    code_apart_of_loans valid codeValid apart (target + 8) 8 (by omega)
  have limit : loan.base.toNat + loan.size ≤ 2^64 := valid
  have snapshot : (s.mem.write64 (reg s 7) (s.mem.read64 (reg s 6))).read64 (reg s 6 + 8) =
      s.mem.read64 (reg s 6 + 8) := by
    rw [into, from8]
    exact read64_after_disjoint_store s.mem (loan.base.toNat + source + 8)
      (loan.base.toNat + target) (s.mem.read64 (reg s 6)) (by omega) (by omega) (Or.inr (by omega))
  obtain ⟨t, trace, steps, len, exit, sp, live, cursorRead, cursorWrite, regs, mem⟩ :=
    compact_copy base cont s image running pc separate
      (readPtr.symm ▸ readable source 8 (by omega) (by omega)) (readPtr8.symm ▸ readable (source + 8) 8 (by omega) (by omega))
      (writePtr.symm ▸ writable target 8 (by omega)) (writePtr8.symm ▸ writable (target + 8) 8 (by omega))
      codeFirst codeSecond snapshot
  refine ⟨t, trace, steps, len, exit, sp, live, ?_, ?_, regs, ?_, ?_, ?_, ?_⟩
  · rw [cursorRead, readPtr, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [cursorWrite, writePtr, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [mem]
    exact image_write64 (image_write64 image codeFirst _) codeSecond _
  · intro a width low h
    rw [mem]
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ (readable a width low h))
  · intro a width h
    simpa only [mem, writable_write64] using writable a width h
  · rw [mem, into8, from8, into, srcAddr]
    exact copy_slot_bytes s.mem _ _ (by omega) (by omega)

set_option maxHeartbeats 3500000 in
/-- The compaction loop copies the surviving suffix and leaves vacated slots as the original last entry. -/
theorem compact_loop (base cont : Word) (loan : Region) (n target source : Nat) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 284)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (8 + 16 * (target + n))) (writable : regionAllows s.mem.canWrite loan)
    (fits : 8 + 16 * (target + n) ≤ loan.size)
    (srcBound : source ≤ target + n) (order : n = 0 ∨ target < source)
    (endPtr : reg s 5 = loan.base + BitVec.ofNat 64 (8 + 16 * (target + n)))
    (srcPtr : reg s 6 = loan.base + BitVec.ofNat 64 (8 + 16 * source))
    (dstPtr : reg s 7 = loan.base + BitVec.ofNat 64 (8 + 16 * target)) :
    let start := RangesRemove.slotAddress loan.base.toNat target
    let fromAddr := RangesRemove.slotAddress loan.base.toNat source
    let past := RangesRemove.slotAddress loan.base.toNat (target + n)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 2 + 12 * n ∧
      t.pc = base + 332 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) ∧
      HasImage base t.mem ∧ regionAllows t.mem.canWrite loan ∧
      memoryBytes t.mem = compactBytes (memoryBytes s.mem) start fromAddr past := by
  induction n generalizing s target source with
  | zero =>
    have done : reg s 7 = reg s 5 := by rw [dstPtr, endPtr, Nat.add_zero]
    obtain ⟨t, trace, path, len, exit, mem, sp, live, regs⟩ :=
      compact_end base cont s image running pc separate done
    refine ⟨t, trace, path, by omega, exit, sp, live, fun r _ _ _ => regs r,
      mem.symm ▸ image, mem.symm ▸ writable, ?_⟩
    rw [mem]
    funext a
    simp [compactBytes, show ¬ (RangesRemove.slotAddress loan.base.toNat target ≤ a ∧
      a < RangesRemove.slotAddress loan.base.toNat target) by omega]
  | succ n ih =>
    let past := target + (n + 1)
    let cursor := min source (past - 1)
    let addr (i : Nat) := loan.base + BitVec.ofNat 64 (8 + 16 * i)
    have bound : loan.base.toNat + loan.size ≤ 2^64 := valid
    have addressDiff (i j : Nat) (inI : i ≤ past) (inJ : j ≤ past) (distinct : i ≠ j) : addr i ≠ addr j := by
      intro eq
      have off : BitVec.ofNat 64 (8 + 16 * i) = BitVec.ofNat 64 (8 + 16 * j) := by
        dsimp only [addr] at eq
        bv_omega
      have natural := congrArg BitVec.toNat off
      have boundI : 8 + 16 * i < 2^64 := by
        have := loan.base.isLt
        have m := Nat.mul_le_mul_left 16 inI
        have limit : 8 + 16 * past ≤ loan.size := fits
        omega
      have boundJ : 8 + 16 * j < 2^64 := by
        have := loan.base.isLt
        have m := Nat.mul_le_mul_left 16 inJ
        have limit : 8 + 16 * past ≤ loan.size := fits
        omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundI, Nat.mod_eq_of_lt boundJ] at natural
      exact distinct (by omega)
    have targetPast : target < past := by dsimp [past]; omega
    have pending : reg s 7 ≠ reg s 5 := by
      rw [dstPtr, endPtr]
      exact addressDiff target past (by omega) (by omega) (by omega)
    obtain ⟨u, front, choose, frontLen, atCopy, uMem, uSP, uRun, uSrc, uRegs⟩ :=
      compact_choose base cont s image running pc separate pending
    have cursorPos : reg u 6 = addr cursor := by
      rw [uSrc, srcPtr, endPtr]
      by_cases h : source = past
      · subst source
        change (if addr past = addr past then addr past - 16 else addr past) = _
        have addrPrev : addr past = addr (past-1) + 16#64 := by
          have arith : 8 + 16 * past = (8 + 16 * (past-1)) + 16 := by omega
          dsimp only [addr]
          rw [arith, BitVec.ofNat_add, BitVec.add_assoc]
        have cursorEq : cursor = past - 1 := Nat.min_eq_right (by omega)
        rw [if_pos rfl, addrPrev, cursorEq]
        change addr (past-1) + 16#64 - 16#64 = _
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show 16#64 + -16#64 = 0#64 by decide, BitVec.add_zero]
      · have inequality := addressDiff source past srcBound (by omega) h
        change (if addr source = addr past then addr source - 16 else addr source) = _
        rw [if_neg inequality, show cursor = source from Nat.min_eq_left (by omega)]
    have dest : reg u 7 = addr target := (uRegs 7 (by decide)).trans dstPtr
    have cursorFits : 8 + 16 * cursor + 16 ≤ loan.size := by
      have upper : cursor ≤ past - 1 := Nat.min_le_right _ _
      have limit : 8 + 16 * past ≤ loan.size := fits
      omega
    have atLeast : target ≤ cursor := by
      have lower : target < source := order.resolve_left (by omega)
      dsimp only [cursor]
      simp [Nat.le_min, show target ≤ past - 1 by omega, show target ≤ source by omega]
    obtain ⟨v, next, copy, len, nextPC, nextSP, nextRun, nextSrc, nextDst, nextRegs,
      nextImage, nextRead, nextWrite, nextBytes⟩ := compact_copy_in_loan base cont u loan (8 + 16 * past)
        (8 + 16 * target) (8 + 16 * cursor) (uMem.symm ▸ image) uRun atCopy separate valid codeValid
        apart (uMem.symm ▸ readable) (uMem.symm ▸ writable) cursorFits (by have upper : cursor ≤ past - 1 := Nat.min_le_right _ _; omega)
        (by omega) (by omega) cursorPos dest
    have nextSource : reg v 6 = addr (cursor+1) := by
      rw [nextSrc]
      congr 2
    have nextTarget : reg v 7 = addr (target+1) := by
      rw [nextDst]
      congr 2
    have nextPast : reg v 5 = addr (target + 1 + n) := by
      rw [nextRegs _ (by decide) (by decide) (by decide), uRegs _ (by decide), endPtr]
      congr 2
      omega
    have nextOrder : n = 0 ∨ target+1 < cursor+1 := by
      by_cases last : n = 0
      · exact Or.inl last
      · refine Or.inr ?_
        have lower : target < source := order.resolve_left (by omega)
        dsimp only [cursor]
        simp [Nat.lt_min, lower, show target < past - 1 by omega]
    have nextFits : 8 + 16 * (target+1+n) ≤ loan.size := by omega
    have upper : cursor+1 ≤ target+1+n := by
      have := Nat.min_le_right source (past - 1)
      omega
    obtain ⟨t, tail, finish, tailLen, exit, sp, live, regs, lastImage, lastWrite, finalBytes⟩ :=
      ih (target+1) (cursor+1) v nextImage nextRun nextPC
        (by rw [show target + 1 + n = past by dsimp [past]; omega]; exact nextRead) nextWrite nextFits upper nextOrder
        nextPast nextSource nextTarget
    refine ⟨t, _, chain_append choose (chain_append copy finish), ?_, exit,
      sp.trans (nextSP.trans uSP), live, ?_, lastImage, lastWrite, ?_⟩
    · simp only [List.length_append, len]
      omega
    · intro r h6 h7 h8
      exact (regs r h6 h7 h8).trans ((nextRegs r h6 h7 h8).trans (uRegs r h6))
    · let slot i := RangesRemove.slotAddress loan.base.toNat i
      have chosen : slot cursor = min (slot source) (slot past - 16) := by
        simp only [slot, cursor, RangesRemove.slotAddress, Nat.min_def]
        split <;> split <;> omega
      have dstNext : slot (target+1) = slot target + 16 := by simp [slot, RangesRemove.slotAddress]; omega
      have srcNext : slot (cursor+1) = min (slot source) (slot past - 16) + 16 := by
        have : slot (cursor+1) = slot cursor + 16 := by simp [slot, RangesRemove.slotAddress]; omega
        rw [this, chosen]
      have unchangedPast : slot (target+1+n) = slot past := by congr 1; dsimp [past]; omega
      have beforeEnd : slot target + 16 ≤ slot past := by dsimp [slot, RangesRemove.slotAddress]; omega
      have gap : slot target + 16 ≤ slot source := by
        have lower : target < source := order.resolve_left (by omega)
        dsimp [slot, RangesRemove.slotAddress]
        omega
      have aligned : ∃ slots, slot past = slot target + 16 * slots := by
        refine ⟨n+1, ?_⟩
        dsimp [slot, past, RangesRemove.slotAddress]
        omega
      have bytes :
          memoryBytes v.mem = fun a => if slot target ≤ a ∧ a < slot target + 16 then
            memoryBytes s.mem (min (slot source) (slot past - 16) + (a - slot target)) else memoryBytes s.mem a := by
        have mapped : memoryBytes v.mem = fun a => if slot target ≤ a ∧ a < slot target + 16 then
            memoryBytes s.mem (slot cursor + (a - slot target)) else memoryBytes s.mem a := by
          rw [uMem] at nextBytes
          have arith (i : Nat) : loan.base.toNat + (8 + 16 * i) = slot i := by
            dsimp [slot, RangesRemove.slotAddress]
            omega
          simpa only [arith] using nextBytes
        simpa only [chosen] using mapped
      have composed := compact_copy_compose (memoryBytes s.mem) (memoryBytes v.mem)
        (slot target) (slot source) (slot past) beforeEnd gap aligned bytes
      change memoryBytes t.mem = compactBytes (memoryBytes s.mem) (slot target) (slot source) (slot past)
      rw [← composed, ← dstNext, ← srcNext, ← unchangedPast]
      exact finalBytes

private def hullStop (a b : Word) : Word := if a < b then b else a

private theorem hullStop_grows (a b : Word) : a.toNat ≤ (hullStop a b).toNat := by
  unfold hullStop
  split <;> bv_omega

/-- All entries whose starts precede the current stop extend the merge scan. -/
theorem overlap_prefix (base cont : Word) (n : Nat) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 116)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (touches : ∀ i < n, let p := prefixPointer i (reg s 6)
      p ≠ reg s 5 ∧ s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8) 8 = true ∧
        (s.mem.read64 p).toNat ≤ (reg s 2).toNat) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 11 * n ∧
      t.pc = s.pc ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 2 = ((List.range n).map (fun i => s.mem.read64 (prefixPointer i (reg s 6) + 8))).foldl
        hullStop (reg s 2) ∧ reg t 3 = reg s 3 - BitVec.ofNat 64 n ∧
      reg t 6 = prefixPointer n (reg s 6) ∧
      (∀ r : BitVec 5, r ≠ 2#5 → r ≠ 3#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg t r = reg s r) := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, [], .nil s, rfl, rfl, rfl, rfl, running, rfl, (BitVec.sub_zero _).symm, rfl,
      fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨inList, loRead, hiRead, meets⟩ := touches 0 (Nat.zero_lt_succ n)
    obtain ⟨u, test, checked, testLength, next, uMem, uSP, uRun, uRegs, _⟩ :=
      overlap_test base cont s image running pc separate inList loRead
    have notLater : ¬ reg s 2 < s.mem.read64 (reg s 6) := by
      change (s.mem.read64 (reg s 6)).toNat ≤ (reg s 2).toNat at meets
      bv_omega
    rw [if_neg notLater] at next
    have cursorSame : reg u 6 = reg s 6 := uRegs 6 (by decide)
    have stopSame : reg u 2 = reg s 2 := uRegs 2 (by decide)
    have countSame : reg u 3 = reg s 3 := uRegs 3 (by decide)
    have readable : u.mem.canRead (reg u 6 + 8) 8 = true := by rwa [uMem, cursorSame]
    obtain ⟨v, take, accept, acceptLength, vPC, vMem, vSP, vRun, vEnd, vCount, vCursor, vRegs⟩ :=
      overlap_accept base cont u (uMem.symm ▸ image) uRun next separate readable
    have sameMem := vMem.trans uMem
    have sameSP := vSP.trans uSP
    have same (r : BitVec 5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
        reg v r = reg s r := (vRegs r h2 h3 h6 h8).trans (uRegs r h7)
    have upper : reg v 5 = reg s 5 := same 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have newCursor : reg v 6 = reg s 6 + 16 := vCursor.trans (congrArg (· + 16) cursorSame)
    have newCount : reg v 3 = reg s 3 - 1 := vCount.trans (congrArg (· - 1) countSame)
    have newStop : reg v 2 = hullStop (reg s 2) (s.mem.read64 (reg s 6 + 8)) := by
      rw [vEnd, uMem, stopSame, cursorSame]
      rfl
    have nextTouches (i : Nat) (hi : i < n) : let p := prefixPointer i (reg v 6)
        p ≠ reg v 5 ∧ v.mem.canRead p 8 = true ∧ v.mem.canRead (p + 8) 8 = true ∧
          (v.mem.read64 p).toNat ≤ (reg v 2).toNat := by
      rw [newCursor, upper, sameMem, newStop]
      obtain ⟨a, b, c, d⟩ := touches (i+1) (Nat.succ_lt_succ hi)
      exact ⟨a, b, c, Nat.le_trans d (hullStop_grows _ _)⟩
    obtain ⟨t, tail, onward, tailLength, tPC, tMem, tSP, tRun, tEnd, tCount, tCursor, tRegs⟩ :=
      ih v (sameMem.symm ▸ image) vRun vPC nextTouches
    refine ⟨t, _, chain_append checked (chain_append accept onward), ?_,
      tPC.trans (vPC.trans pc.symm), tMem.trans sameMem, tSP.trans sameSP, tRun, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, testLength, acceptLength, tailLength]
      omega
    · rw [tEnd, newStop, sameMem, newCursor, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    · have stepNat : BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1#64 := by
        rw [BitVec.ofNat_add]
      rw [tCount, newCount, stepNat]
      generalize BitVec.ofNat 64 n = k
      bv_omega
    · rw [tCursor, newCursor]
      rfl
    · intro r h2 h3 h6 h7 h8
      exact (tRegs r h2 h3 h6 h7 h8).trans (same r h2 h3 h6 h7 h8)

set_option maxHeartbeats 2600000 in
/-- Compaction plus the final three stores realizes the byte image of the chosen splice. -/
theorem compact_finalize (base cont : Word) (s : State) (loan : Region) (first past count : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 272)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (8 + 16 * count)) (writable : regionAllows s.mem.canWrite loan)
    (fits : 8 + 16 * count ≤ loan.size) (ordered : first < past ∧ past ≤ count)
    (header : reg s 0 = loan.base) (link : reg s 30 = cont)
    (start : reg s 4 = loan.base + BitVec.ofNat 64 (8 + 16 * first))
    (upper : reg s 5 = loan.base + BitVec.ofNat 64 (8 + 16 * count))
    (source : reg s 6 = loan.base + BitVec.ofNat 64 (8 + 16 * past)) :
    let slot := RangesRemove.slotAddress loan.base.toNat first
    let dst := RangesRemove.slotAddress loan.base.toNat (first+1)
    let src := RangesRemove.slotAddress loan.base.toNat past
    let edge := RangesRemove.slotAddress loan.base.toNat count
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 10 + 12 * (count - (first+1)) ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofBitVec ((reg s 3).extractLsb' 0 8)
        else if slot ≤ a ∧ a < slot + 8 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 1).toNat).getD (a-slot) 0
        else if slot + 8 ≤ a ∧ a < slot + 16 then
          (EthLib.Base.ByteOrder.toLE 8 (reg s 2).toNat).getD (a-slot-8) 0
        else compactBytes (memoryBytes s.mem) dst src edge a := by
  let slot := RangesRemove.slotAddress loan.base.toNat first
  let dst := RangesRemove.slotAddress loan.base.toNat (first+1)
  let src := RangesRemove.slotAddress loan.base.toNat past
  let edge := RangesRemove.slotAddress loan.base.toNat count
  obtain ⟨u, front, dispatch, len, branch, mem, sp, live, assigned, regs⟩ :=
    compact_dispatch base cont s image running pc separate
  have finishFrom (v : State) (stepsTrace : List Obs) (stepsPath : Chain (locatedTransition base cont) s stepsTrace v)
      (bound : stepsTrace.length ≤ 5 + 12 * (count - (first+1)))
      (finish : v.pc = base + 332) (liveV : v.status = .Running) (vSP : v.sp = s.sp)
      (vImage : HasImage base v.mem) (writableV : regionAllows v.mem.canWrite loan)
      (vRegs : ∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → reg v r = reg s r)
      (vBytes : memoryBytes v.mem = compactBytes (memoryBytes s.mem) dst src edge) :
      ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 10 + 12 * (count - (first+1)) ∧
        t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
        (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
        memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofBitVec ((reg s 3).extractLsb' 0 8)
          else if slot ≤ a ∧ a < slot + 8 then
            (EthLib.Base.ByteOrder.toLE 8 (reg s 1).toNat).getD (a-slot) 0
          else if slot + 8 ≤ a ∧ a < slot + 16 then
            (EthLib.Base.ByteOrder.toLE 8 (reg s 2).toNat).getD (a-slot-8) 0
          else compactBytes (memoryBytes s.mem) dst src edge a := by
    obtain ⟨t, tail, epilogue, len, exit, result, stack, liveT, regsT, output⟩ :=
      finalize_in_loan base cont v loan (8 + 16 * first) liveV finish (disjoint_sites separate _ (by decide))
        ((vRegs 30 (by decide) (by decide) (by decide)).trans link) vImage valid codeValid apart
        writableV (by omega) (by omega)
        ((vRegs 0 (by decide) (by decide) (by decide)).trans header)
        ((vRegs 4 (by decide) (by decide) (by decide)).trans start)
    refine ⟨t, _, chain_append stepsPath epilogue, ?_, exit, result, stack.trans vSP, liveT, ?_, ?_⟩
    · rw [List.length_append, len]
      omega
    · intro r high
      exact (regsT r (by bv_omega)).trans (vRegs r (by bv_omega) (by bv_omega) (by bv_omega))
    · have addr : loan.base.toNat + (8 + 16 * first) = slot := by
        dsimp [slot, RangesRemove.slotAddress]
        omega
      rwa [vRegs 3 (by decide) (by decide) (by decide), vRegs 1 (by decide) (by decide) (by decide),
        vRegs 2 (by decide) (by decide) (by decide), vBytes, addr] at output
  have targetReg : reg s 4 + 16 = loan.base + BitVec.ofNat 64 (8 + 16 * (first+1)) := by
    rw [start, BitVec.add_assoc]
    change loan.base + (BitVec.ofNat 64 (8 + 16 * first) + BitVec.ofNat 64 16) = _
    rw [← BitVec.ofNat_add]
    congr 2
  have equal : (reg s 4 + 16 = reg s 6) ↔ past = first + 1 := by
    rw [targetReg, source]
    constructor
    · intro eq
      have equalOff : BitVec.ofNat 64 (8 + 16 * (first+1)) =
          BitVec.ofNat 64 (8 + 16 * past) := by bv_omega
      have linear : loan.base.toNat + loan.size ≤ 2^64 := valid
      have p : loan.base.toNat < 2^64 := loan.base.isLt
      have off₁ : 8 + 16 * (first+1) < 2^64 := by omega
      have off₂ : 8 + 16 * past < 2^64 := by omega
      have natural := congrArg BitVec.toNat equalOff
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off₁, Nat.mod_eq_of_lt off₂] at natural
      omega
    · intro eq
      rw [eq]
  by_cases skip : past = first + 1
  · rw [if_pos (equal.mpr skip)] at branch
    have same : edge = dst + 16 * (count-(first+1)) := by
      unfold edge dst RangesRemove.slotAddress
      omega
    have srcEq : src = dst := by unfold src dst; rw [skip]
    refine finishFrom u front dispatch (by omega) branch live sp (mem.symm ▸ image)
      (mem.symm ▸ writable) (fun r _ h7 _ => regs r h7) ?_
    rw [srcEq, same, compact_same_cursor, mem]
  · rw [if_neg (fun eq => skip (equal.mp eq))] at branch
    let n := count - (first+1)
    have countEq : first+1+n = count := by dsimp [n]; omega
    have atBound : reg u 5 = loan.base + BitVec.ofNat 64 (8 + 16 * (first+1+n)) := by
      rw [regs 5 (by decide), upper, countEq]
    have atRead := (regs 6 (by decide)).trans source
    have atWrite := assigned.trans targetReg
    obtain ⟨v, mid, loop, loopLen, finish, vSP, vLive, vRegs, vImage, vWrite, vBytes⟩ :=
      compact_loop base cont loan n (first+1) past u (mem.symm ▸ image) live branch separate
        valid codeValid apart (by rw [countEq, mem]; exact readable) (mem.symm ▸ writable) (by rwa [countEq])
        (by rw [countEq]; exact ordered.2) (Or.inr (by omega)) atBound atRead atWrite
    rw [countEq, mem] at vBytes
    exact finishFrom v _ (chain_append dispatch loop) (by rw [List.length_append, len]; dsimp [n] at loopLen; omega)
      finish vLive (vSP.trans sp) vImage vWrite (fun r h6 h7 h8 => (vRegs r h6 h7 h8).trans (regs r h7)) vBytes

/-- The first non-touching entry starts compaction without changing the chosen interval. -/
theorem overlap_finish_scan (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 116)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (gap : reg s 6 = reg s 5 ∨
      (s.mem.canRead (reg s 6) 8 = true ∧ reg s 2 < s.mem.read64 (reg s 6))) :
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 5 ∧
      t.pc = base + 272 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 7#5 → reg t r = reg s r) := by
  by_cases done : reg s 6 = reg s 5
  · obtain ⟨t, trace, path, len, exit, mem, sp, live, regs⟩ :=
      overlap_end base cont s image running pc separate done
    exact ⟨t, trace, path, by omega, exit, mem, sp, live, fun r _ => regs r⟩
  · obtain ⟨readable, later⟩ := gap.resolve_left done
    obtain ⟨t, trace, path, len, exit, mem, sp, live, regs, _⟩ :=
      overlap_test base cont s image running pc separate done readable
    rw [if_pos later] at exit
    exact ⟨t, trace, path, by omega, exit, mem, sp, live, regs⟩

set_option maxHeartbeats 2700000 in
/-- The merge extends the chosen interval, compacts the affected suffix and commits. -/
theorem merge_from_first (base cont : Word) (s : State) (loan : Region) (first past count : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 96)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base (8 + 16 * count)) (writable : regionAllows s.mem.canWrite loan)
    (fits : 8 + 16 * count ≤ loan.size) (ordered : first < past ∧ past ≤ count)
    (header : reg s 0 = loan.base) (link : reg s 30 = cont)
    (initialCount : reg s 3 = BitVec.ofNat 64 count)
    (start : reg s 4 = loan.base + BitVec.ofNat 64 (8 + 16 * first))
    (upper : reg s 5 = loan.base + BitVec.ofNat 64 (8 + 16 * count))
    (touches : ∀ i < past - (first+1), let p := prefixPointer i (reg s 4 + 16)
      p ≠ reg s 5 ∧ s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8) 8 = true ∧
        (s.mem.read64 p).toNat ≤ (reg s 2).toNat)
    (gap : let n := past - (first+1)
      let cursor := prefixPointer n (reg s 4 + 16)
      let mergedStop := ((List.range n).map (fun i => s.mem.read64 (prefixPointer i (reg s 4 + 16) + 8))).foldl
        hullStop (hullStop (reg s 2) (reg s 8))
      cursor = reg s 5 ∨ (s.mem.canRead cursor 8 = true ∧ mergedStop < s.mem.read64 cursor)) :
    let slot := RangesRemove.slotAddress loan.base.toNat first
    let dst := RangesRemove.slotAddress loan.base.toNat (first+1)
    let src := RangesRemove.slotAddress loan.base.toNat past
    let edge := RangesRemove.slotAddress loan.base.toNat count
    let mergedStart := if reg s 7 < reg s 1 then reg s 7 else reg s 1
    let mergedStop := ((List.range (past-(first+1))).map
      (fun i => s.mem.read64 (prefixPointer i (reg s 4 + 16) + 8))).foldl
      hullStop (hullStop (reg s 2) (reg s 8))
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧
      trace.length ≤ 20 + 11 * (past - (first+1)) + 12 * (count-(first+1)) ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then
        UInt8.ofBitVec ((BitVec.ofNat 64 (count + first + 1 - past)).extractLsb' 0 8)
        else if slot ≤ a ∧ a < slot + 8 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStart.toNat).getD (a-slot) 0
        else if slot + 8 ≤ a ∧ a < slot + 16 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStop.toNat).getD (a-slot-8) 0
        else compactBytes (memoryBytes s.mem) dst src edge a := by
  let n := past - (first+1)
  obtain ⟨u, front, initialized, frontLen, frontPC, frontMem, frontSP, frontRun,
    uStart, uEnd, uCursor, uRegs⟩ := init_overlap base cont s image running pc separate
  have uStop : reg u 2 = hullStop (reg s 2) (reg s 8) := uEnd
  have uUpper : reg u 5 = reg s 5 := uRegs 5 (by decide) (by decide) (by decide)
  have conditions (i : Nat) (hi : i < n) : let p := prefixPointer i (reg u 6)
      p ≠ reg u 5 ∧ u.mem.canRead p 8 = true ∧ u.mem.canRead (p + 8) 8 = true ∧
        (u.mem.read64 p).toNat ≤ (reg u 2).toNat := by
    rw [uCursor, uUpper, frontMem, uStop]
    obtain ⟨a,b,c,d⟩ := touches i hi
    exact ⟨a,b,c,Nat.le_trans d (hullStop_grows _ _)⟩
  obtain ⟨v, checks, scan, scanLen, scanPC, scanMem, scanSP, scanRun, vEnd, vCount, vCursor,
    vRegs⟩ := overlap_prefix base cont n u (frontMem.symm ▸ image) frontRun frontPC separate conditions
  have checkedMem := scanMem.trans frontMem
  have endState : reg v 2 = ((List.range n).map
      (fun i => s.mem.read64 (prefixPointer i (reg s 4 + 16) + 8))).foldl
      hullStop (hullStop (reg s 2) (reg s 8)) := by
    rw [vEnd, uCursor, frontMem, uStop]
  have vUpper : reg v 5 = reg s 5 := (vRegs 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans uUpper
  have fence : reg v 6 = reg v 5 ∨
      (v.mem.canRead (reg v 6) 8 = true ∧ reg v 2 < v.mem.read64 (reg v 6)) := by
    rw [vCursor, vUpper, uCursor, checkedMem, endState]
    exact gap
  obtain ⟨w, test, stop, stopLength, stopPC, stopMem, stopSP, stopRun, stopRegs⟩ :=
    overlap_finish_scan base cont v (checkedMem.symm ▸ image) scanRun (scanPC.trans frontPC)
      separate fence
  have wMem := stopMem.trans checkedMem
  have sameV (r : BitVec 5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
      reg w r = reg u r := (stopRegs r h7).trans (vRegs r h2 h3 h6 h7 h8)
  have same (r : BitVec 5) (h1 : r ≠ 1#5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5) (h6 : r ≠ 6#5)
      (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) : reg w r = reg s r :=
    (sameV r h2 h3 h6 h7 h8).trans (uRegs r h1 h2 h6)
  have wHeader := (same 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans header
  have wLink := (same 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans link
  have wStart := (same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start
  have wUpper := (stopRegs 5 (by decide)).trans (vUpper.trans upper)
  have wSource : reg w 6 = loan.base + BitVec.ofNat 64 (8 + 16 * past) := by
    rw [stopRegs 6 (by decide), vCursor, uCursor, start, prefixPointer_add, BitVec.add_assoc, BitVec.add_assoc]
    change loan.base + (BitVec.ofNat 64 (8 + 16 * first) + (BitVec.ofNat 64 16 + BitVec.ofNat 64 (16*n))) = _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    dsimp [n]
    omega
  have wCount : reg w 3 = BitVec.ofNat 64 (count + first + 1 - past) := by
    rw [stopRegs 3 (by decide), vCount, uRegs 3 (by decide) (by decide) (by decide), initialCount]
    have lastCount : count + first + 1 - past = count - n := by dsimp [n]; omega
    rw [lastCount]
    have sizeLimit : loan.base.toNat + loan.size ≤ 2^64 := valid
    have a : count < 2^64 := by omega
    have b : n < 2^64 := by dsimp [n]; omega
    have c : count - n < 2^64 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt c]
    rw [show 2^64 - n + count = 2^64 + (count - n) by dsimp [n]; omega]
    simp [Nat.mod_eq_of_lt c]
  obtain ⟨t, tail, compact, tailLen, ret, ok, sp, live, regs, output⟩ :=
    compact_finalize base cont w loan first past count (wMem.symm ▸ image) stopRun stopPC separate
      valid codeValid apart (wMem.symm ▸ readable) (wMem.symm ▸ writable)
      fits ordered wHeader wLink wStart wUpper wSource
  refine ⟨t, _, chain_append initialized (chain_append scan (chain_append stop compact)),
    ?_, ret, ok, sp.trans (stopSP.trans (scanSP.trans frontSP)), live, ?_, ?_⟩
  · simp only [List.length_append, frontLen, scanLen]
    dsimp [n] at *
    omega
  · intro r high
    exact (regs r high).trans (same r (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega) (by bv_omega) (by bv_omega))
  · have startValue : reg w 1 = (if reg s 7 < reg s 1 then reg s 7 else reg s 1) :=
      (sameV 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans uStart
    have endValue := (stopRegs 2 (by decide)).trans endState
    rwa [startValue, endValue, wCount, wMem] at output

set_option maxHeartbeats 2600000 in
/-- The legal entry path finds the first overlapping slot without modifying memory. -/
theorem choose_first_overlap (base cont : Word) (s : State) (count index : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (countWord : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 count)
    (fits : ¬ s.mem.read64 (reg s 1 + 16) < BitVec.ofNat 64 count)
    (earlier : ∀ i < index, let p := prefixPointer i (reg s 0 + 8)
      p ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * count) ∧ s.mem.canRead (p + 8) 8 = true ∧
        s.mem.read64 (p + 8) < s.mem.read64 (reg s 1))
    (touches : let p := prefixPointer index (reg s 0 + 8)
      p ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * count) ∧
        s.mem.canRead (p + 8) 8 = true ∧ s.mem.canRead p 8 = true ∧
        (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (p + 8)).toNat ∧
        ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 p) :
    let p := prefixPointer index (reg s 0 + 8)
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 22 + 7 * index ∧
      t.pc = base + 96 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 0 = reg s 0 ∧ reg t 1 = s.mem.read64 (reg s 1) ∧
      reg t 2 = s.mem.read64 (reg s 1 + 8) ∧ reg t 3 = BitVec.ofNat 64 count ∧
      reg t 4 = p ∧ reg t 5 = reg s 0 + 8 + BitVec.ofNat 64 (16 * count) ∧
      reg t 7 = s.mem.read64 p ∧ reg t 8 = s.mem.read64 (p + 8) ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by rwa [countWord]
  obtain ⟨u, init, enter, enterLen, enterPC, enterMem, enterSP, enterRun,
    start, stop, n, pointer, limit, _, enterRegs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead supported countFits ordered
  rw [countWord] at n limit
  have scale : BitVec.ofNat 64 count <<< (4 : Nat) = BitVec.ofNat 64 (16 * count) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mul_comm 16]
  rw [scale] at limit
  have before (i : Nat) (hi : i < index) : let p := prefixPointer i (reg u 4)
      p ≠ reg u 5 ∧ u.mem.canRead (p + 8) 8 = true ∧ u.mem.read64 (p + 8) < reg u 1 := by
    rw [pointer, limit, enterMem, start]
    exact earlier i hi
  obtain ⟨v, skips, skip, skipsLen, skipPC, skipMem, skipSP, skipRun, skipPtr, skipRegs, _⟩ :=
    scan_skip_prefix base cont index u (enterMem.symm ▸ image) enterRun enterPC
      (disjoint_sites separate _ (by decide)) before
  have vm := skipMem.trans enterMem
  have vp : reg v 4 = prefixPointer index (reg s 0 + 8) := by rw [skipPtr, pointer, prefixPointer_add]
  have vl : reg v 5 = reg s 0 + 8 + BitVec.ofNat 64 (16 * count) :=
    (skipRegs 5 (by decide) (by decide)).trans limit
  have vs : reg v 1 = s.mem.read64 (reg s 1) := (skipRegs 1 (by decide) (by decide)).trans start
  have ve : reg v 2 = s.mem.read64 (reg s 1 + 8) := (skipRegs 2 (by decide) (by decide)).trans stop
  have hit : reg v 4 ≠ reg v 5 ∧
      v.mem.canRead (reg v 4 + 8) 8 = true ∧ v.mem.canRead (reg v 4) 8 = true ∧
      (reg v 1).toNat ≤ (v.mem.read64 (reg v 4 + 8)).toNat ∧
      ¬ reg v 2 < v.mem.read64 (reg v 4) := by
    rw [vp, vl, vm, vs, ve]
    exact touches
  obtain ⟨w, candidate, choose, chooseLen, choosePC, chooseMem, chooseSP, chooseRun,
    chooseRegs, high, _⟩ := scan_candidate base cont v (vm.symm ▸ image) skipRun (skipPC.trans enterPC)
      (disjoint_sites separate _ (by decide)) hit.1 hit.2.1 hit.2.2.2.1
  have wRead : w.mem.canRead (reg w 4) 8 = true := by
    rw [chooseMem, chooseRegs _ (by decide)]
    exact hit.2.2.1
  obtain ⟨t, test, tested, testLen, testPC, testMem, testSP, testRun, testRegs, low, _⟩ :=
    test_candidate base cont w ((chooseMem.trans vm).symm ▸ image) chooseRun choosePC
      (disjoint_sites separate _ (by decide)) wRead
  rw [chooseMem, chooseRegs 2#5 (by decide), chooseRegs 4 (by decide),
    if_neg (show ¬ reg v 2#5 < v.mem.read64 (reg v 4) from hit.2.2.2.2)] at testPC
  have rv (r : BitVec 5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) : reg t r = reg v r :=
    (testRegs r h7).trans (chooseRegs r h8)
  have ru (r : BitVec 5) (h4 : r ≠ 4#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) : reg t r = reg u r :=
    (rv r h7 h8).trans (skipRegs r h4 h8)
  refine ⟨t, _, chain_append enter (chain_append skip (chain_append choose tested)), ?_, testPC,
    testMem.trans (chooseMem.trans vm), testSP.trans (chooseSP.trans (skipSP.trans enterSP)),
    testRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, enterLen, skipsLen, chooseLen, testLen]
    split <;> omega
  · exact (ru 0 (by decide) (by decide) (by decide)).trans (enterRegs 0 (Or.inl rfl))
  · exact (rv 1 (by decide) (by decide)).trans vs
  · exact (rv 2 (by decide) (by decide)).trans ve
  · exact (ru 3 (by decide) (by decide) (by decide)).trans n
  · exact (rv 4 (by decide) (by decide)).trans vp
  · exact (rv 5 (by decide) (by decide)).trans vl
  · rwa [chooseMem, chooseRegs 4 (by decide), vm, vp] at low
  · have value := (testRegs 8 (by decide)).trans high
    rwa [vm, vp] at value
  · intro r hr
    exact (ru r (by bv_omega) (by bv_omega) (by bv_omega)).trans (enterRegs r (Or.inr (by bv_omega)))

private def lossReadFirst : Instr := .ldr .W64 .X64 false (.gpr 7) (.UnscaledOffset (.gpr 5) (-16))
private def lossReadLast : Instr := .ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 5) (-8))
private def lossCountOffset : Instr := .addSubImm .W64 .SUB (.gpr 3) (.gpr 4) 8 false
private def lossCountBase : Instr := .addSubShift .W64 .SUB (.gpr 3) (.gpr 3) (.gpr 0) .LSL 0
private def lossCountSlots : Instr := .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 4 63

set_option maxHeartbeats 3500000 in
/-- Widening uses the last interval's endpoints and computes the retained prefix count. -/
theorem loss_widen (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 228)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (readFirst : s.mem.canRead (reg s 5 - 16) 8 = true)
    (readLast : s.mem.canRead (reg s 5 - 8) 8 = true) :
    let lastStart := s.mem.read64 (reg s 5 - 16)
    let lastStop := s.mem.read64 (reg s 5 - 8)
    let start := if lastStart < reg s 1 then lastStart else reg s 1
    let stop := hullStop (reg s 2) lastStop
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length = 11 ∧
      t.pc = base + 272 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      reg t 1 = start ∧ reg t 2 = stop ∧ reg t 6 = reg s 5 ∧
      reg t 3 = ((reg s 4 - 8 - reg s 0) >>> (4 : Nat)) + 1 ∧
      (∀ r : BitVec 5, r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 →
        reg t r = reg s r) := by
  let lastStart := s.mem.read64 (reg s 5#5 - 16#64)
  let lastStop := s.mem.read64 (reg s 5#5 - 8#64)
  let start := if lastStart < reg s 1#5 then lastStart else reg s 1#5
  let stop := hullStop (reg s 2#5) lastStop
  let off := reg s 4#5 - 8#64
  let delta := off - reg s 0#5
  let entries := delta >>> (4 : Nat)
  let loadA := (s.writeReg64 (.gpr 7) lastStart).advancePC
  let compareA := (loadA.setPState (compareFlags lastStart (reg s 1#5))).advancePC
  let selectA := (compareA.writeReg64 (.gpr 1) start).advancePC
  let loadB := (selectA.writeReg64 (.gpr 8) lastStop).advancePC
  let compareB := (loadB.setPState (compareFlags lastStop (reg s 2#5))).advancePC
  let selectB := (compareB.writeReg64 (.gpr 2) stop).advancePC
  let subOff := (selectB.writeReg64 (.gpr 3) off).advancePC
  let subBase := (subOff.writeReg64 (.gpr 3) delta).advancePC
  let shift := (subBase.writeReg64 (.gpr 3) entries).advancePC
  let increment := (shift.writeReg64 (.gpr 3) (entries + 1#64)).advancePC
  let ready := (increment.writeReg64 (.gpr 6) (reg s 5#5)).advancePC
  have pc58 : loadA.pc = base + 232 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc59 : compareA.pc = base + 236 := by
    change loadA.pc + 4 = _
    rw [pc58, BitVec.add_assoc]
    rfl
  have pc60 : selectA.pc = base + 240 := by
    change compareA.pc + 4 = _
    rw [pc59, BitVec.add_assoc]
    rfl
  have pc61 : loadB.pc = base + 244 := by
    change selectA.pc + 4 = _
    rw [pc60, BitVec.add_assoc]
    rfl
  have pc62 : compareB.pc = base + 248 := by
    change loadB.pc + 4 = _
    rw [pc61, BitVec.add_assoc]
    rfl
  have pc63 : selectB.pc = base + 252 := by
    change compareB.pc + 4 = _
    rw [pc62, BitVec.add_assoc]
    rfl
  have pc64 : subOff.pc = base + 256 := by
    change selectB.pc + 4 = _
    rw [pc63, BitVec.add_assoc]
    rfl
  have pc65 : subBase.pc = base + 260 := by
    change subOff.pc + 4 = _
    rw [pc64, BitVec.add_assoc]
    rfl
  have pc66 : shift.pc = base + 264 := by
    change subBase.pc + 4 = _
    rw [pc65, BitVec.add_assoc]
    rfl
  have pc67 : increment.pc = base + 268 := by
    change shift.pc + 4 = _
    rw [pc66, BitVec.add_assoc]
    rfl
  have pc68 : ready.pc = base + 272 := by
    change increment.pc + 4 = _
    rw [pc67, BitVec.add_assoc]
    rfl
  have readA : (program base).evalInst lossReadFirst s = loadA := by
    have addr : s.readReg64 (.gpr 5#5) + 18446744073709551600#64 = reg s 5#5 - 16#64 := by
      change reg s 5#5 + (-16#64) = reg s 5#5 - 16#64
      rw [BitVec.sub_eq_add_neg]
    have allowed : s.mem.canRead (reg s 5#5 - 16#64) 8 = true := readFirst
    simp [lossReadFirst, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg, addr, allowed,
      loadA, lastStart]
  have cmpA : (program base).evalInst (compare 7 1) loadA = compareA := by
    have lhs : reg loadA 7 = lastStart := by
      simp [loadA, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have rhs : reg loadA 1 = reg s 1 := by
      simp [loadA, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    rw [compareRegs, lhs, rhs]
    rfl
  have selA : (program base).evalInst selectStart compareA = selectA := by
    change (compareA.writeReg64 (.gpr 1)
      (if !(compareFlags lastStart (reg s 1#5)).c then lastStart else reg s 1#5)).advancePC = _
    rw [flagsLower]
    by_cases h : lastStart < reg s 1#5 <;> simp [h, selectA, start]
  have readB : (program base).evalInst lossReadLast selectA = loadB := by
    have addr : selectA.readReg64 (.gpr 5#5) + 18446744073709551608#64 = reg s 5#5 - 8#64 := by
      rw [BitVec.sub_eq_add_neg]
      simp [selectA, compareA, loadA, reg, State.advancePC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    have allowed : selectA.mem.canRead (reg s 5#5 - 8#64) 8 = true := readLast
    simp [lossReadLast, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg, addr, allowed,
      loadB, lastStop] <;> rfl
  have cmpB : (program base).evalInst (compare 8 2) loadB = compareB := by
    have lhs : reg loadB 8 = lastStop := by
      simp [loadB, reg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have rhs : reg loadB 2 = reg s 2 := by
      simp [loadB, selectA, compareA, loadA, reg, State.advancePC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    rw [compareRegs, lhs, rhs]
    rfl
  have selB : (program base).evalInst selectStop compareB = selectB := by
    change (compareB.writeReg64 (.gpr 2)
      (if (compareFlags lastStop (reg s 2#5)).c && !(compareFlags lastStop (reg s 2#5)).z
        then lastStop else reg s 2#5)).advancePC = _
    rw [flagsHigher]
    by_cases h : reg s 2#5 < lastStop <;> simp [h, selectB, stop, hullStop]
  have offEq : (program base).evalInst lossCountOffset selectB = subOff := by
    change (selectB.writeReg64 (.gpr 3) (AddWithCarry64 (reg s 4#5) (~~~(8 : Word)) true).1).advancePC = _
    rw [subtractCarry]
    rfl
  have baseEq : (program base).evalInst lossCountBase subOff = subBase := by
    simp [lossCountBase, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
      shiftVal, shift64, reg, subBase, subOff, selectB, compareB, loadB, selectA, compareA, loadA,
      delta, State.advancePC, State.setPState, State.readReg64, State.writeReg64, RegFile.read,
      RegFile.write, subtractCarry]
  have shifted (v : Word) : evalBitfield .W64 .UBFM v v 4 63 = v >>> (4 : Nat) := rfl
  have shiftEq : (program base).evalInst lossCountSlots subBase = shift := by
    change (subBase.writeReg64 (.gpr 3) (evalBitfield .W64 .UBFM delta delta 4 63)).advancePC = _
    rw [shifted]
  have plusOne : (program base).evalInst increaseCount shift = increment := by
    change (shift.writeReg64 (.gpr 3) (AddWithCarry64 entries 1#64 false).1).advancePC = _
    rw [addCarry]
  have upper : (program base).evalInst takeUpper increment = ready := by
    simp [takeUpper, ready, increment, shift, subBase, subOff, selectB, compareB, loadB,
      selectA, compareA, loadA, Program.evalInst, execInstWithSvc, execLogicalShift, State.readReg,
      State.readReg64, State.writeReg, evalLogical, shiftVal, shift64, reg, State.setPState,
      State.advancePC, State.writeReg64, RegFile.read, RegFile.write]
  have step57 := at_step (site := ⟨57, by decide⟩) (inst := lossReadFirst) (s := s) image
    pc running (by rw [pc]; exact separate 228 (by decide)) (by decide +kernel)
  rw [readA] at step57
  have step58 := at_step (site := ⟨58, by decide⟩) (inst := (compare 7 1)) (s := loadA) image
    pc58 running (by rw [pc58]; exact separate 232 (by decide)) (by decide +kernel)
  rw [cmpA] at step58
  have step59 := at_step (site := ⟨59, by decide⟩) (inst := selectStart) (s := compareA) image
    pc59 running (by rw [pc59]; exact separate 236 (by decide)) (by decide +kernel)
  rw [selA] at step59
  have step60 := at_step (site := ⟨60, by decide⟩) (inst := lossReadLast) (s := selectA) image
    pc60 running (by rw [pc60]; exact separate 240 (by decide)) (by decide +kernel)
  rw [readB] at step60
  have step61 := at_step (site := ⟨61, by decide⟩) (inst := (compare 8 2)) (s := loadB) image
    pc61 running (by rw [pc61]; exact separate 244 (by decide)) (by decide +kernel)
  rw [cmpB] at step61
  have step62 := at_step (site := ⟨62, by decide⟩) (inst := selectStop) (s := compareB) image
    pc62 running (by rw [pc62]; exact separate 248 (by decide)) (by decide +kernel)
  rw [selB] at step62
  have step63 := at_step (site := ⟨63, by decide⟩) (inst := lossCountOffset) (s := selectB) image
    pc63 running (by rw [pc63]; exact separate 252 (by decide)) (by decide +kernel)
  rw [offEq] at step63
  have step64 := at_step (site := ⟨64, by decide⟩) (inst := lossCountBase) (s := subOff) image
    pc64 running (by rw [pc64]; exact separate 256 (by decide)) (by decide +kernel)
  rw [baseEq] at step64
  have step65 := at_step (site := ⟨65, by decide⟩) (inst := lossCountSlots) (s := subBase) image
    pc65 running (by rw [pc65]; exact separate 260 (by decide)) (by decide +kernel)
  rw [shiftEq] at step65
  have step66 := at_step (site := ⟨66, by decide⟩) (inst := increaseCount) (s := shift) image
    pc66 running (by rw [pc66]; exact separate 264 (by decide)) (by decide +kernel)
  rw [plusOne] at step66
  have step67 := at_step (site := ⟨67, by decide⟩) (inst := takeUpper) (s := increment) image
    pc67 running (by rw [pc67]; exact separate 268 (by decide)) (by decide +kernel)
  rw [upper] at step67
  refine ⟨ready, _, .next step57 (.next step58 (.next step59 (.next step60 (.next step61 (.next step62 (.next step63 (.next step64 (.next step65 (.next step66 (.next step67 (.nil ready))))))))))),
    rfl, pc68, rfl, rfl, running, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro r h1 h2 h3 h6 h7 h8
    simp [ready, increment, shift, subBase, subOff, selectB, compareB, loadB, selectA, compareA,
      loadA, start, stop, lastStart, lastStop, hullStop, reg, entries, delta, off, State.advancePC,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, *]

attribute [local irreducible] compareFlags

private def chooseLastLoss : Instr := .bCond .NE 8
private def rewindLoss : Instr := .addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 16 false

set_option maxHeartbeats 2000000 in
/-- Full loss lists enter the widening path and choose the last slot if the scan reached the end. -/
theorem loss_dispatch (base cont : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 160)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (full : reg s 3 = 4) (loss : reg s 6 = 4) :
    let first := if reg s 4 = reg s 5 then reg s 4 - 16 else reg s 4
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 7 ∧
      t.pc = base + 228 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ reg t 4 = first ∧
      (∀ r : BitVec 5, r ≠ 4#5 → reg t r = reg s r) := by
  let compared := (s.setPState (compareFlags (reg s 3#5) (reg s 6#5))).advancePC
  let fullState := compared.setPC (base + 208)
  let capChecked := (fullState.setPState (compareFlags (reg s 6#5) 4)).advancePC
  let accepted := capChecked.advancePC
  let slotChecked := (accepted.setPState (compareFlags (reg s 4#5) (reg s 5#5))).advancePC
  let direct := slotChecked.setPC (base + 228)
  let rewind := slotChecked.advancePC
  let widened := (rewind.writeReg64 (.gpr 4) (reg s 4#5 - 16#64)).advancePC
  have pc41 : compared.pc = base + 164 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc53 : capChecked.pc = base + 212 := by
    change base + 208 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have pc54 : accepted.pc = base + 216 := by
    change capChecked.pc + 4 = _
    rw [pc53, BitVec.add_assoc]
    rfl
  have pc55 : slotChecked.pc = base + 220 := by
    change accepted.pc + 4 = _
    rw [pc54, BitVec.add_assoc]
    rfl
  have branch1 : (program base).evalInst branchFull compared = fullState := by
    change (if (compareFlags (reg s 3#5) (reg s 6#5)).z then compared.setPC (compared.pc + 44)
      else compared.advancePC) = _
    have eq : reg s 3#5 = reg s 6#5 := full.trans loss.symm
    rw [compareZero, eq, pc41]
    simp [fullState, BitVec.add_assoc]
  have branch2 : (program base).evalInst branchFullAck capChecked = accepted := by
    change (if !(compareFlags (reg s 6#5) 4).z then capChecked.setPC (capChecked.pc + 148)
      else capChecked.advancePC) = _
    rw [compareZero, show reg s 6#5 = 4 from loss]
    simp [accepted]
  have cmp40 := at_step (site := ⟨40, by decide⟩) (inst := compare 3 6) image
    pc running (by rw [pc]; exact separate 160 (by decide)) (by decide +kernel)
  rw [compareRegs] at cmp40
  have branch41 := at_step (site := ⟨41, by decide⟩) (inst := branchFull) (s := compared) image
    pc41 running (by rw [pc41]; exact separate 164 (by decide)) (by decide +kernel)
  rw [branch1] at branch41
  have cmp52 := at_step (site := ⟨52, by decide⟩) (inst := cmp4) (s := fullState) image
    rfl running (separate 208 (by decide)) (by decide +kernel)
  change locatedTransition base cont fullState (observe cmp4 fullState)
    ((program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) fullState) at cmp52
  have cmpCap : (program base).evalInst cmp4 fullState = capChecked := by
    rw [cmp4, cmpCapacity]
    rfl
  change locatedTransition base cont fullState (observe cmp4 fullState)
    ((program base).evalInst cmp4 fullState) at cmp52
  rw [cmpCap] at cmp52
  have branch53 := at_step (site := ⟨53, by decide⟩) (inst := branchFullAck) (s := capChecked) image
    pc53 running (by rw [pc53]; exact separate 212 (by decide)) (by decide +kernel)
  rw [branch2] at branch53
  have cmp54 := at_step (site := ⟨54, by decide⟩) (inst := compare 4 5) (s := accepted) image
    pc54 running (by rw [pc54]; exact separate 216 (by decide)) (by decide +kernel)
  have cmpSlot : (program base).evalInst (compare 4 5) accepted = slotChecked := by
    rw [compareRegs]
    change (accepted.setPState (compareFlags (reg accepted 4#5) (reg accepted 5#5))).advancePC = _
    have reads (r : BitVec 5) : reg accepted r = reg s r := by
      simp [accepted, capChecked, fullState, compared, reg, State.advancePC, State.setPC,
        State.setPState, State.readReg64]
    rw [reads 4#5, reads 5#5]
  rw [cmpSlot] at cmp54
  have slotMemory : slotChecked.mem = s.mem := by
    simp [slotChecked, accepted, capChecked, fullState, compared, State.advancePC, State.setPState,
      State.setPC]
  have slotImage : HasImage base slotChecked.mem := by simpa only [slotMemory] using image
  have slotRun : slotChecked.status = .Running := by
    simpa [slotChecked, accepted, capChecked, fullState, compared, State.advancePC, State.setPState,
      State.setPC] using running
  have slotApart : slotChecked.pc ≠ cont := by rw [pc55]; exact separate 220 (by decide)
  have decoded55 : decode (words[55]'(by decide)) = some chooseLastLoss := by decide +kernel
  have branch55 := at_step (base := base) (cont := cont) (site := ⟨55, by decide⟩)
    (inst := chooseLastLoss) (s := slotChecked) slotImage pc55 slotRun slotApart decoded55
  by_cases last : reg s 4#5 = reg s 5#5
  · have step : (program base).evalInst chooseLastLoss slotChecked = rewind := by
      change (if !(compareFlags (reg s 4#5) (reg s 5#5)).z then slotChecked.setPC (slotChecked.pc + 8)
        else slotChecked.advancePC) = _
      rw [compareZero]
      simp [last, rewind]
    rw [step] at branch55
    have pc56 : rewind.pc = base + 224 := by
      change slotChecked.pc + 4 = _
      rw [pc55, BitVec.add_assoc]
      rfl
    have pc57 : widened.pc = base + 228 := by
      change rewind.pc + 4 = _
      rw [pc56, BitVec.add_assoc]
      rfl
    have select : (program base).evalInst rewindLoss rewind = widened := by
      simp [rewindLoss, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
        State.writeReg, widened, rewind, slotChecked, accepted, capChecked,
        fullState, compared, reg, State.advancePC, State.setPState, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      have arith (x : Word) : (AddWithCarry64 x 18446744073709551599#64 true).1 = x - 16#64 :=
        subtractCarry x 16#64
      rw [arith]
    have rewindMem : rewind.mem = s.mem := by simpa only [rewind, State.advancePC] using slotMemory
    have rewindImage : HasImage base rewind.mem := by simpa only [rewindMem] using image
    have rewindRun : rewind.status = .Running := by simpa only [rewind, State.advancePC] using slotRun
    have rewindApart : rewind.pc ≠ cont := by rw [pc56]; exact separate 224 (by decide)
    have decoded56 : decode (words[56]'(by decide)) = some rewindLoss := by decide +kernel
    have goBack := at_step (base := base) (cont := cont) (site := ⟨56, by decide⟩)
      (inst := rewindLoss) (s := rewind) rewindImage pc56 rewindRun rewindApart decoded56
    rw [select] at goBack
    have widenedMem : widened.mem = s.mem := by
      simpa [widened, State.advancePC, State.writeReg64] using rewindMem
    have widenedSP : widened.sp = s.sp := by
      simp [widened, rewind, slotChecked, accepted, capChecked, fullState, compared,
        State.advancePC, State.writeReg64, State.setPC, State.setPState]
    have widenedRun : widened.status = .Running := by
      simpa [widened, State.advancePC, State.writeReg64] using rewindRun
    refine ⟨widened, _, .next cmp40 (.next branch41 (.next cmp52 (.next branch53 (.next cmp54
      (.next branch55 (.next goBack (.nil widened))))))), Nat.le_refl 7,
      pc57, widenedMem, widenedSP, widenedRun, ?_, ?_⟩
    · change reg widened 4#5 = (if reg s 4#5 = reg s 5#5 then reg s 4#5 - 16#64 else reg s 4#5)
      rw [if_pos last]
      simp [widened, reg, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    · intro r h
      simp [widened, rewind, slotChecked, accepted, capChecked, fullState, compared, reg,
        State.advancePC, State.setPC, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, h]
  · have step : (program base).evalInst chooseLastLoss slotChecked = direct := by
      change (if !(compareFlags (reg s 4#5) (reg s 5#5)).z then slotChecked.setPC (slotChecked.pc + 8)
        else slotChecked.advancePC) = _
      rw [compareZero]
      simp [last, direct, pc55, BitVec.add_assoc]
    rw [step] at branch55
    have directMem : direct.mem = s.mem := by simpa only [direct, State.setPC] using slotMemory
    have directSP : direct.sp = s.sp := by
      simp [direct, slotChecked, accepted, capChecked, fullState, compared, State.advancePC, State.setPC, State.setPState]
    have directLive : direct.status = .Running := by simpa only [direct, State.setPC] using slotRun
    refine ⟨direct, _, .next cmp40 (.next branch41 (.next cmp52 (.next branch53 (.next cmp54
      (.next branch55 (.nil direct)))))), (show 6 ≤ 7 by decide),
      rfl, directMem, directSP, directLive, ?_, ?_⟩
    · change reg direct 4#5 = (if reg s 4#5 = reg s 5#5 then reg s 4#5 - 16#64 else reg s 4#5)
      rw [if_neg last]
      simp [direct, slotChecked, accepted, capChecked, fullState, compared, State.advancePC,
        State.setPC, State.setPState, reg, State.readReg64]
    · intro r _
      simp [direct, slotChecked, accepted, capChecked, fullState, compared, State.advancePC,
        State.setPC, State.setPState, reg, State.readReg64]

end Quic.RangesAdd.ARM64
