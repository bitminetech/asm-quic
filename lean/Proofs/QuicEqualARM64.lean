import Expected.QuicEqualARM64
import Proofs.QuicEqualReference
import Std.Tactic.BVDecide

namespace Quic.Equal.ARM64
open Arm64
open scoped Classical

set_option maxHeartbeats 900000

set_option linter.unusedSimpArgs false

theorem decodeImage : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

theorem fetchImage (base : Address) (memory : Memory) (loaded : HasImage base memory)
    (i : Fin words.length) :
    (program base).fetchMem memory (site base i.val) = some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

private theorem advance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i + 1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stepAt {base s t u} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val)
    (exec : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    {events : List Event} {event : Event}
    (obs : observation (instructions[i.val]'(by exact i.isLt)) s = event)
    (tail : Executes base events t u) : Executes base (event :: events) s u := by
  rw [← obs]
  have fetched := fetchImage base s.mem loaded i
  rw [← pc] at fetched
  apply Executes.next running fetched
  rwa [exec]

private def afterPrefix (base : Address) (s : State) : State :=
  ((s.writeReg64 .x2 (s.mem.read64 (getCount s))).writeReg64 .x4 0).setPC (site base 2)

private theorem entrySteps (base : Address) (s : State) (entry : Entry base s) :
    Executes base (entryTrace base s) s (afterPrefix base s) := by
  let a := (s.writeReg64 .x2 (s.mem.read64 (getCount s))).setPC (site base 1)
  have pc : s.pc = site base 0 := by simpa [site, address] using entry.pc
  have canRead : s.mem.canRead (s.readReg64 .x2) 8 = true := entry.countRead
  change Executes base [(base, some (getCount s, 8), none), _] s _
  refine stepAt ⟨0, by decide⟩ entry.image entry.running pc (t := a) ?_ ?_ ?_
  · simp [a, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
      State.writeReg, State.writeReg64, getCount, canRead, pc, advance]
  · simp [observation, instructions, evalAddrMode, entry.pc, getCount]
  · refine stepAt (s := a) ⟨1, by decide⟩ entry.image entry.running rfl (t := afterPrefix base s) ?_ rfl (.stop _)
    simp [afterPrefix, a, instructions, Program.evalInst, execInstWithSvc, State.advancePC,
      State.setPC, State.writeReg, State.writeReg64, advance]

private def updateReg (s : State) (r : Reg) (v : Address) (pc : Address) : State :=
  (s.writeReg64 r v).setPC pc

private def firstByte (s : State) := s.mem.read8 (getA s)
private def secondByte (s : State) := s.mem.read8 (getB s)

private abbrev r6 := Reg.gpr 6

private def afterIteration (base : Address) (s : State) : State :=
  let a := (s.writeReg64 .x0 (address (getA s) 1)).writeReg64 .x5 ((firstByte s).zeroExtend 64)
  let b := (a.writeReg64 .x1 (address (getB s) 1)).writeReg64 r6 ((secondByte s).zeroExtend 64)
  let c := (b.writeReg64 .x5 ((firstByte s ^^^ secondByte s).zeroExtend 64)).writeReg64 .x4 (reduce (getAcc s) (firstByte s) (secondByte s))
  updateReg c .x2 (getCount s - 1) (site base 2)

private theorem subCarry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem iterationSteps (base : Address) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site base 2) (nonempty : getCount s ≠ 0)
    (first : s.mem.canRead (getA s) 1 = true) (second : s.mem.canRead (getB s) 1 = true) :
    Executes base (iteration base (getA s) (getB s)) s (afterIteration base s) := by
  let a := s.setPC (site base 3)
  let b := updateReg (a.writeReg64 .x0 (address (getA s) 1)) .x5 ((firstByte s).zeroExtend 64) (site base 4)
  let c := updateReg (b.writeReg64 .x1 (address (getB s) 1)) r6 ((secondByte s).zeroExtend 64) (site base 5)
  let d := updateReg c .x5 ((firstByte s ^^^ secondByte s).zeroExtend 64) (site base 6)
  let e := updateReg d .x4 (reduce (getAcc s) (firstByte s) (secondByte s)) (site base 7)
  let f := updateReg e .x2 (getCount s - 1) (site base 8)
  change s.readReg64 .x2 ≠ 0#64 at nonempty
  change s.mem.canRead (s.regs.regs 0#5) 1 = true at first
  change s.mem.canRead (s.regs.regs 1#5) 1 = true at second
  have subtractOne (x : Address) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1 := subCarry x 1
  change Executes base (_ :: _ :: _ :: _ :: _ :: _ :: _ :: []) s _
  refine stepAt ⟨2, by decide⟩ loaded running pc (t := a) ?_ ?_ ?_
  · simp [a, instructions, Program.evalInst, execInstWithSvc, State.readReg,
      State.advancePC, State.setPC, pc, nonempty, advance]
  · simp [observation, instructions, pc]
  · refine stepAt (s := a) ⟨3, by decide⟩ loaded running rfl (t := b) ?_ ?_ ?_
    · simp [a, b, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
        evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
        first, updateReg, firstByte, getA, address, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, advance]
    · rfl
    · refine stepAt (s := b) ⟨4, by decide⟩ loaded running rfl (t := c) ?_ ?_ ?_
      · simp [a, b, c, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
          evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
          second, updateReg, secondByte, getB, address, State.readReg64, State.writeReg, State.writeReg64,
          RegFile.read, RegFile.write, advance]
      · simp [observation, instructions, b, a, updateReg, evalAddrMode, getB, State.setPC,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      · refine stepAt (s := c) ⟨5, by decide⟩ loaded running rfl (t := d) ?_ rfl ?_
        · simp [a, b, c, d, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
            updateReg, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
            RegFile.read, RegFile.write, shiftVal, shift32, State.readReg32, State.writeReg32, evalLogical, advance]
        · refine stepAt (s := d) ⟨6, by decide⟩ loaded running rfl (t := e) ?_ rfl ?_
          · simp [a, b, c, d, e, instructions, reduce, Program.evalInst, execInstWithSvc, State.advancePC,
              State.setPC, updateReg, getAcc, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
              RegFile.read, RegFile.write, shiftVal, shift64, evalLogical, advance]
          · refine stepAt (s := e) ⟨7, by decide⟩ loaded running rfl (t := f) ?_ rfl ?_
            · simp [a, b, c, d, e, f, instructions, Program.evalInst, execInstWithSvc, State.advancePC,
                State.setPC, updateReg, getCount, State.readReg, State.readReg64, State.writeReg,
                State.writeReg64, RegFile.read, RegFile.write, evalAddSub, subtractOne, advance]
            · refine stepAt (s := f) ⟨8, by decide⟩ loaded running rfl (t := afterIteration base s) ?_ rfl (.stop _)
              have jump : site base 8 + (-24#64) = site base 2 := by
                change base + 32#64 + (-24#64) = base + 8#64
                bv_omega
              change f.setPC (site base 8 + (-24#64)) = _
              rw [jump]
              simp [afterIteration, f, e, d, c, b, a, updateReg, State.setPC, State.writeReg64,
                RegFile.write, RegFile.read]

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 68 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc :=  base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 17 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec pc 4 = true ∧
    (m.write8 pointer byte).read32 pc = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte store preserves every instruction word when its
destination is separated from all 68 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 68 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded


private def compareFlags (x : Address) : PState :=
  (AddWithCarry64 x (~~~0#64) true).2

private def result (acc : Address) : Address := if acc = 0 then 1 else 0

private def afterConclusion (s : State) : State :=
  let written := s.setMem (s.mem.write64 (getOutput s) (result (getAcc s)))
  let cleared := ((((written.writeReg64 .x4 0).writeReg64 .x5 0).writeReg64 r6 0).writeReg64 .x0 0)
  (cleared.setPState (compareFlags 0)).setPC (s.readReg64 .lr)

private theorem conclusionSteps (base : Address) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site base 2) (empty : getCount s = 0)
    (write : s.mem.canWrite (getOutput s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 68 → address (getOutput s) i ≠ address base j) :
    Executes base (conclusion base (getOutput s)) s (afterConclusion s) := by
  let a := s.setPC (site base 9)
  let b := (a.setPState (compareFlags (getAcc s))).setPC (site base 10)
  let c := updateReg b .x4 (result (getAcc s)) (site base 11)
  let d := (c.setMem (s.mem.write64 (getOutput s) (result (getAcc s)))).setPC (site base 12)
  let e := updateReg d .x4 0 (site base 13)
  let f := updateReg e .x5 0 (site base 14)
  let g := updateReg f r6 0 (site base 15)
  let h := (updateReg g .x0 0 (site base 16)).setPState (compareFlags 0)
  have stored : HasImage base d.mem := preserveImage64 loaded apart _
  have target : site base 2 + 28#64 = site base 9 := by
    change base + 8#64 + 28#64 = base + 36#64
    bv_omega
  have empty : s.readReg64 .x2 = 0#64 := empty
  change s.mem.canWrite (s.regs.regs 3#5) 8 = true at write
  have subZero (x : Address) : (AddWithCarry64 x 18446744073709551615#64 true).1 = x := by
    simpa using subCarry x 0
  have testZero (x : Address) : (compareFlags x).z = (x == 0) := by
    change ((AddWithCarry64 x 18446744073709551615#64 true).1 == 0) = _
    rw [subZero]
  change Executes base (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: []) s _
  refine stepAt ⟨2, by decide⟩ loaded running pc (t := a) ?_ ?_ ?_
  · simp [a, instructions, Program.evalInst, execInstWithSvc, State.readReg,
      State.advancePC, State.setPC, target, pc, empty, advance]
  · simp [observation, instructions, pc]
  · refine stepAt (s := a) ⟨9, by decide⟩ loaded running rfl (t := b) ?_ rfl ?_
    · simp [a, b, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
        State.setPState, evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        RegFile.read, RegFile.write, compareFlags, getAcc, advance]
    · refine stepAt (s := b) ⟨10, by decide⟩ loaded running rfl (t := c) ?_ rfl ?_
      · simp [a, b, c, result, instructions, Program.evalInst, execInstWithSvc, ConditionHolds,
          State.advancePC, State.setPC, State.setPState, State.readReg, State.readReg64, State.writeReg,
          State.writeReg64, RegFile.read, RegFile.write, updateReg, testZero, advance]
      · refine stepAt (s := c) ⟨11, by decide⟩ loaded running rfl (t := d) ?_ ?_ ?_
        · simp [a, b, c, d, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
            State.setPState, State.setMem, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
            AddrMode.baseReg, Memory.writeSized, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
            RegFile.read, RegFile.write, updateReg, getOutput, write, advance]
        · simp [a, b, c, instructions, observation, evalAddrMode, getOutput, updateReg, State.setPState,
            State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
        · refine stepAt (s := d) ⟨12, by decide⟩ stored running rfl (t := e) ?_ rfl ?_
          · simp [e, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
              updateReg, State.writeReg, State.writeReg64, advance]
            exact advance base 12
          · refine stepAt (s := e) ⟨13, by decide⟩ stored running rfl (t := f) ?_ rfl ?_
            · simp [f, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
                updateReg, State.writeReg, State.writeReg64, advance]
              exact advance base 13
            · refine stepAt (s := f) ⟨14, by decide⟩ stored running rfl (t := g) ?_ rfl ?_
              · simp [g, instructions, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
                  updateReg, State.writeReg, State.writeReg64, advance]
                exact advance base 14
              · refine stepAt (s := g) ⟨15, by decide⟩ stored running rfl (t := h) ?_ rfl ?_
                · have emptyRaw : s.regs.regs 2#5 = 0#64 := empty
                  simp [a, b, c, d, e, f, g, h, instructions, Program.evalInst, execInstWithSvc, State.advancePC,
                    State.setPC, State.setPState, State.setMem, updateReg, State.writeReg, State.writeReg64,
                    State.readReg, State.readReg64, RegFile.read, RegFile.write, evalAddSub, compareFlags,
                    subZero, advance, emptyRaw]
                · refine stepAt (s := h) ⟨16, by decide⟩ stored running rfl (t := afterConclusion s) ?_ rfl (.stop _)
                  simp [a, b, c, d, e, f, g, h, afterConclusion, instructions, Program.evalInst, execInstWithSvc,
                    State.setPC, State.setPState, State.setMem, updateReg, State.writeReg64,
                    State.readReg64, RegFile.read, RegFile.write]
                  funext i
                  by_cases clear : i = 4#5 <;> simp [clear]

private theorem appendExec {base s t u events next}
    (first : Executes base events s t) (rest : Executes base next t u) :
    Executes base (events ++ next) s u := by
  induction first with
  | stop => exact rest
  | next running loaded _ ih => exact .next running loaded (ih rest)

private theorem frameTrans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun i high => (tu.1 i high).trans (st.1 i high), ?_⟩
  have other := congrArg
    (fun v : State => { v with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem }) tu.2
  exact other.trans st.2

private theorem framePrefix (base : Address) (s : State) : Frame s (afterPrefix base s) := by
  refine ⟨?_, rfl⟩
  intro i high
  have h₂ : i ≠ 2#5 := by rintro rfl; simp at high
  have h₄ : i ≠ 4#5 := by rintro rfl; simp at high
  simp [afterPrefix, State.writeReg64, State.setPC, RegFile.read, RegFile.write, h₂, h₄]

private theorem frameIteration (base : Address) (s : State) : Frame s (afterIteration base s) := by
  refine ⟨?_, rfl⟩
  intro i high
  have low (j : BitVec 5) (bound : j.toNat ≤ 6) : i ≠ j := by
    rintro rfl
    omega
  simp [afterIteration, updateReg, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    if_neg (low 0#5 (by decide)), if_neg (low 1#5 (by decide)), if_neg (low 2#5 (by decide)), if_neg (low 4#5 (by decide)),
    if_neg (low 5#5 (by decide)), if_neg (low 6#5 (by decide))]

private theorem frameConclusion (s : State) : Frame s (afterConclusion s) := by
  refine ⟨?_, rfl⟩
  intro i high
  have low (j : BitVec 5) (bound : j.toNat ≤ 6) : i ≠ j := by
    rintro rfl
    omega
  simp [afterConclusion, State.writeReg64, State.setPC, State.setPState, State.setMem, RegFile.read,
    RegFile.write, if_neg (low 0#5 (by decide)), if_neg (low 4#5 (by decide)), if_neg (low 5#5 (by decide)), if_neg (low 6#5 (by decide))]

private structure LoopReady (base : Address) (s : State) (n : Nat) : Prop where
  pc : s.pc = site base 2
  running : s.status = .Running
  image : HasImage base s.mem
  count : (getCount s).toNat = n
  firstRead : ∀ i, i < n → s.mem.canRead (address (getA s) i) 1 = true
  secondRead : ∀ i, i < n → s.mem.canRead (address (getB s) i) 1 = true
  outputWrite : s.mem.canWrite (getOutput s) 8 = true
  imageApart : ∀ i, i < 8 → ∀ j, j < 68 → address (getOutput s) i ≠ address base j

private theorem matchedZero (m : ByteMemory) (a b : Address) : matched m a b 0 := by
  intro i ilt
  omega

private theorem runLoop (base : Address) (s : State) (n : Nat) (h : LoopReady base s n) :
    ∃ out, Executes base (loopTrace base (getA s) (getB s) (getOutput s) n) s out ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      getA out = 0 ∧ getB out = address (getB s) n ∧ getCount out = 0 ∧
      getOutput out = getOutput s ∧
      out.mem = s.mem.write64 (getOutput s)
        (if getAcc s = 0 ∧ matched s.mem.read8 (getA s) (getB s) n then 1 else 0) ∧
      Frame s out ∧ Scrubbed out := by
  classical
  induction n generalizing s with
  | zero =>
    have empty : getCount s = 0 := BitVec.eq_of_toNat_eq h.count
    refine ⟨afterConclusion s,
      conclusionSteps base s h.image h.running h.pc empty h.outputWrite h.imageApart,
      rfl, h.running, ?_, ?_, ?_, ?_, ?_, frameConclusion s, ?_⟩
    all_goals
      simp [afterConclusion, Scrubbed, State.writeReg64, State.setPC, State.setPState, State.setMem,
        State.readReg64, RegFile.read, RegFile.write, result, address, empty, matchedZero,
        getA, getB, getCount, getOutput, getAcc, compareFlags]
    · exact empty
    · decide +kernel
  | succ n ih =>
    let next := afterIteration base s
    have nonzero : getCount s ≠ 0 := by
      intro zero
      have count := h.count
      simp [zero] at count
    have firstRead : s.mem.canRead (getA s) 1 = true := by simpa [address] using h.firstRead 0 (by omega)
    have secondRead : s.mem.canRead (getB s) 1 = true := by simpa [address] using h.secondRead 0 (by omega)
    have first := iterationSteps base s h.image h.running h.pc nonzero firstRead secondRead
    have nextA : getA next = address (getA s) 1 := by
      simp [next, afterIteration, updateReg, getA, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have nextB : getB next = address (getB s) 1 := by
      simp [next, afterIteration, updateReg, getB, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have nextCount : getCount next = getCount s - 1 := by
      simp [next, afterIteration, updateReg, getCount, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have nextOutput : getOutput next = getOutput s := by
      simp [next, afterIteration, updateReg, getOutput, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have nextAcc : getAcc next = reduce (getAcc s) (firstByte s) (secondByte s) := by
      simp [next, afterIteration, updateReg, getAcc, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have nextLR : next.readReg64 .lr = s.readReg64 .lr := by
      simp [next, afterIteration, updateReg, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have down : (getCount next).toNat = n := by
      rw [nextCount, BitVec.toNat_sub]
      have bound := (getCount s).isLt
      have count := h.count
      change (2^64 - 1 + (getCount s).toNat) % 2^64 = n
      rw [show 2^64 - 1 + (getCount s).toNat = 2^64 + n by omega]
      simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    have again : LoopReady base next n := by
      refine ⟨rfl, h.running, h.image, down, ?_, ?_, ?_, ?_⟩
      · intro i bound
        change s.mem.canRead (address (getA next) i) 1 = true
        rw [nextA, addressNext]
        exact h.firstRead (1 + i) (by omega)
      · intro i bound
        change s.mem.canRead (address (getB next) i) 1 = true
        rw [nextB, addressNext]
        exact h.secondRead (1 + i) (by omega)
      · change s.mem.canWrite (getOutput next) 8 = true
        exact nextOutput ▸ h.outputWrite
      · intro i hi j hj
        rw [nextOutput]
        exact h.imageApart i hi j hj
    obtain ⟨out, ran, ret, running, status, b, count, output, memory, frame, clear⟩ := ih next again
    rw [nextA, nextB, nextOutput] at ran
    rw [nextLR] at ret
    rw [nextB, addressNext, Nat.add_comm] at b
    rw [nextOutput] at output
    refine ⟨out, appendExec first ran, ret, running, status, b, count, output, ?_,
      frameTrans (frameIteration base s) frame, clear⟩
    change out.mem = s.mem.write64 (getOutput next)
      (if getAcc next = 0 ∧ matched s.mem.read8 (getA next) (getB next) n then 1 else 0) at memory
    rw [nextAcc, nextA, nextB, nextOutput] at memory
    have same : (reduce (getAcc s) (firstByte s) (secondByte s) = 0 ∧
        matched s.mem.read8 (address (getA s) 1) (address (getB s) 1) n) ↔
        getAcc s = 0 ∧ matched s.mem.read8 (getA s) (getB s) (n + 1) := by
      rw [reduction, matchedNext, and_assoc]
      rfl
    by_cases h : getAcc s = 0 ∧ matched s.mem.read8 (getA s) (getB s) (n + 1)
    · rw [if_pos (same.mpr h)] at memory
      rw [if_pos h]
      exact memory
    · rw [if_neg (fun h' => h (same.mp h'))] at memory
      rw [if_neg h]
      exact memory

private theorem loopLength (base a b output : Address) (n : Nat) :
    (loopTrace base a b output n).length = 7 * n + 9 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.length_append, ih]
    change 7 + (7 * n + 9) = 7 * (n+1) + 9
    omega

theorem fetchedCall : CallExpected := by
  classical
  intro base s entry
  let next := afterPrefix base s
  let n := (s.mem.read64 (getCount s)).toNat
  have nextA : getA next = getA s := by
    simp [next, afterPrefix, getA, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have nextB : getB next = getB s := by
    simp [next, afterPrefix, getB, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have nextCount : (getCount next).toNat = n := by
    simp [n, next, afterPrefix, getCount, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have nextOutput : getOutput next = getOutput s := by
    simp [next, afterPrefix, getOutput, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have nextAcc : getAcc next = 0 := by
    simp [next, afterPrefix, getAcc, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have nextLR : next.readReg64 .lr = s.readReg64 .lr := by
    simp [next, afterPrefix, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have loop : LoopReady base next n := by
    refine ⟨rfl, entry.running, entry.image, nextCount, ?_, ?_, ?_, ?_⟩
    · intro i bound
      change s.mem.canRead (address (getA next) i) 1 = true
      exact nextA ▸ entry.firstRead i bound
    · intro i bound
      change s.mem.canRead (address (getB next) i) 1 = true
      exact nextB ▸ entry.secondRead i bound
    · change s.mem.canWrite (getOutput next) 8 = true
      exact nextOutput ▸ entry.outputWrite
    · intro i hi j hj
      rw [nextOutput]
      exact entry.imageApart i hi j hj
  obtain ⟨out, ran, ret, running, status, b, count, output, memory, frame, clear⟩ := runLoop base next n loop
  rw [nextA, nextB, nextOutput] at ran
  refine ⟨out, appendExec (entrySteps base s entry) ran, ?_, ret.trans nextLR, running, status,
    by simpa [nextB] using b, count, output.trans nextOutput, ?_,
    frameTrans (framePrefix base s) frame, clear⟩
  · simp [traceAt, entryTrace, loopLength]
  · change out.mem = s.mem.write64 (getOutput next)
      (if getAcc next = 0 ∧ matched s.mem.read8 (getA next) (getB next) n then 1 else 0) at memory
    rw [nextAcc, nextA, nextB, nextOutput] at memory
    change out.mem = s.mem.write64 (getOutput s)
      (if span s.mem.read8 (getA s) n = span s.mem.read8 (getB s) n then 1 else 0)
    by_cases h : matched s.mem.read8 (getA s) (getB s) n
    · have equal := (spanEquality s.mem.read8 (getA s) (getB s) n).mpr h
      rw [if_pos equal]
      rw [if_pos (And.intro (Eq.refl (0 : Address)) h)] at memory
      exact memory
    · have different := fun eq => h ((spanEquality s.mem.read8 (getA s) (getB s) n).mp eq)
      rw [if_neg different]
      rw [if_neg (fun h' : ((0 : Address) = 0) ∧ matched s.mem.read8 (getA s) (getB s) n => h h'.2)] at memory
      exact memory

end Quic.Equal.ARM64
