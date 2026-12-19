import Std.Tactic.BVDecide
import Requirements.QuicVlenARM64
import Proofs.QuicVlenReference

namespace Quic.Vlen.ARM64
open Arm64

def instructions : List Instr :=
  [.ldr .W64 .W64 false .x2 (.Offset .x0 0),
   .addSubImm .W64 .SUBS .xzr .x2 64 false, .bCond .CC 36,
   .moveWide .W64 .MOVZ .x3 16384 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0, .bCond .CC 32,
   .moveWide .W64 .MOVZ .x3 16384 16,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0, .bCond .CC 28,
   .moveWide .W64 .MOVZ .x2 8 0, .b 24,
   .moveWide .W64 .MOVZ .x2 1 0, .b 16,
   .moveWide .W64 .MOVZ .x2 2 0, .b 8,
   .moveWide .W64 .MOVZ .x2 4 0,
   .str .X64 .x2 (.Offset .x1 0), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have site := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_words
    dsimp only at site
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at site
    exact Option.some.inj site
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem run_at {base : BitVec 64} {s : State} (i : Fin words.length) (n : Nat)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    run (program base) (n + 1) s =
      ((run (program base) n ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s)).map
        (fun (t, trace) => (t, observe (instructions[i.val]'(by exact i.isLt)) s ++ trace))) := by
  have fetched : (program base).fetchMem s.mem s.pc = some (instructions[i.val]'(by exact i.isLt)) :=
    pc ▸ fetch_instruction loaded i
  simp only [run, running, if_true, fetched]
  change (run (program base) n ((program base).evalInst instructions[i.val] s)).bind _ = _
  cases run (program base) n ((program base).evalInst instructions[i.val] s) <;> rfl

theorem load_input (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .W64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, State.writeReg,
    State.writeReg64, readable]

theorem store_output (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.str .X64 .x2 (.Offset .x1 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x2))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, writable]

def compareFlags (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem compare_borrow (x y : BitVec 64) :
    (!(compareFlags x y).c) = x.ult y := by
  change (!(1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb) = decide (x.toNat < y.toNat)
  simp only [BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_not]
  have hx := x.isLt
  have hy := y.isLt
  have sumBound : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have carryBound : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [show 65 - 1 = 64 by decide, show (1#65).toNat = 1 by decide,
    Nat.mod_eq_of_lt sumBound, Nat.mod_eq_of_lt carryBound, ← decide_not]
  by_cases h : x.toNat < y.toNat
  · have noCarry : ¬ 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    simp [h, noCarry]
  · have carry : 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    simp [h, carry]

theorem compare_imm (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 64 false) s =
      (s.setPState (compareFlags (s.readReg64 .x2) 64)).advancePC := by
  rfl

theorem compare_reg (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 .x3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    State.writeReg64, evalAddSub, compareFlags]

theorem branch_lo (base : BitVec 64) (s : State) (delta x y : BitVec 64)
    (compare : s.pstate = compareFlags x y) :
    (program base).evalInst (.bCond .CC delta) s =
      if x.toNat < y.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, compare]
  rw [compare_borrow]
  simp [BitVec.ult]

theorem write64_frame (m : Memory) (p v a : BitVec 64)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p v).read8 a = m.read8 a := by
  have h (i : Nat) (hi : i < 8) (m' : Memory) (b : BitVec 8) :
      (m'.write8 (p + BitVec.ofNat 64 i) b).read8 a = m'.read8 a := by
    simp [Memory.read8, Memory.write8, outside i hi]
  unfold Memory.write64
  rw [h 7 (by decide), h 6 (by decide), h 5 (by decide), h 4 (by decide),
    h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)]

/-- A store outside the instruction image leaves it executable and unchanged. -/
theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 76 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 19 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

theorem preserveImage64 {base pointer v : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i j, i < 8 → j < 76 →
      pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (m.write64 pointer v) := by
  unfold Memory.write64
  exact preserveImage (preserveImage (preserveImage (preserveImage
    (preserveImage (preserveImage (preserveImage (preserveImage loaded
      (fun j hj => apart 0 j (by decide) hj) _)
      (fun j hj => apart 1 j (by decide) hj) _)
      (fun j hj => apart 2 j (by decide) hj) _)
      (fun j hj => apart 3 j (by decide) hj) _)
      (fun j hj => apart 4 j (by decide) hj) _)
      (fun j hj => apart 5 j (by decide) hj) _)
      (fun j hj => apart 6 j (by decide) hj) _)
      (fun j hj => apart 7 j (by decide) hj) _

theorem movz_effect (base : BitVec 64) (s : State) (r : Reg) (imm : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ r imm shift) s =
      (s.writeReg64 r ((imm.zeroExtend 64) <<< shift)).advancePC := by rfl

theorem jump (base : BitVec 64) (s : State) (delta : BitVec 64) :
    (program base).evalInst (.b delta) s = s.setPC (s.pc + delta) := by rfl

theorem ret (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by rfl

theorem run_tail (base : BitVec 64) (s : State)
    (pc : s.pc = base + 64)
    (running : s.status = .Running)
    (image : HasImage base s.mem)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (apart : ∀ i j, i < 8 → j < 76 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    run (program base) 3 s =
      some (((s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x2))).writeReg64 .x0 0).setPC
        (s.readReg64 .lr),
        [.fetch (base + 64), .write (s.readReg64 .x1) 8, .fetch (base + 68),
         .fetch (base + 72), .returnTo (s.readReg64 .lr)]) := by
  let written := (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x2))).advancePC
  let status := (written.writeReg64 .x0 0).advancePC
  have writtenImage : HasImage base written.mem := preserveImage64 image apart
  have wr := run_at ⟨16, by decide⟩ 2 image running pc
  have st := run_at ⟨17, by decide⟩ 1 writtenImage (show written.status = .Running from running)
    (show written.pc = base + 68 by
      simp [written, State.advancePC, State.setMem, pc, BitVec.add_assoc])
  have rt := run_at ⟨18, by decide⟩ 0
    (show HasImage base status.mem from writtenImage) (show status.status = .Running from running)
    (show status.pc = base + 72 by
      simp [status, written, State.advancePC, State.setMem,
        State.writeReg64, pc, BitVec.add_assoc])
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at wr st rt
  rw [wr, store_output _ _ writable]
  change (run (program base) 2 written).map _ = _
  rw [st, movz_effect]
  change ((run (program base) 1 status).map _).map _ = _
  rw [rt, ret]
  simp [run, observe, evalAddrMode, MemWidth.bytes, status, written, State.advancePC, State.setPC,
    State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    pc, BitVec.add_assoc]

/-- The trace exposes only the selected width, call addresses, and return target. -/
def expectedTrace (base : BitVec 64) (s : State) : List Observation :=
  let middle :=
    if fuel s = 8 then [4, 8, 44, 48]
    else if fuel s = 11 then [4, 8, 12, 16, 20, 52, 56]
    else if fuel s = 13 then [4, 8, 12, 16, 20, 24, 28, 32, 60]
    else [4, 8, 12, 16, 20, 24, 28, 32, 36, 40]
  [.fetch base, .read (s.readReg64 .x0) 8] ++
    middle.map (fun off => .fetch (base + BitVec.ofNat 64 off)) ++
    [.fetch (base + 64), .write (s.readReg64 .x1) 8, .fetch (base + 68),
     .fetch (base + 72), .returnTo (s.readReg64 .lr)]

def finished (initial final : State) (selected : BitVec 64) : Prop :=
  final.mem = initial.mem.write64 (initial.readReg64 .x1) selected ∧
  final.readReg64 .x0 = 0 ∧ final.pc = initial.readReg64 .lr ∧ final.sp = initial.sp ∧
  final.status = .Running ∧ final.trace = initial.trace ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → final.regs.read i = initial.regs.read i)

set_option linter.unusedSimpArgs false in
private theorem short_path (base : BitVec 64) (s : State) (entry : Entry base s)
    (short : (s.mem.read64 (s.readReg64 .x0)).toNat < 64) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧ finished s t 1 ∧ t.vregs = s.vregs := by
  simp only [final, fuel, short, if_true]
  let a := (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC
  let b := (a.setPState (compareFlags (a.readReg64 .x2) 64)).advancePC
  let c := b.setPC (base + 44)
  let d := (c.writeReg64 .x2 1).advancePC
  let e := d.setPC (base + 64)
  have load := run_at ⟨0, by decide⟩ 7 entry.image entry.running (by simpa using entry.entryPC)
  have cmp := run_at ⟨1, by decide⟩ 6
    (show HasImage base a.mem from entry.image) (show a.status = .Running from entry.running)
    (show a.pc = base + 4 by simp [a, State.advancePC, State.writeReg64, entry.entryPC])
  have br := run_at ⟨2, by decide⟩ 5
    (show HasImage base b.mem from entry.image) (show b.status = .Running from entry.running)
    (show b.pc = base + 8 by
      simp [b, a, State.advancePC, State.writeReg64, State.setPState, entry.entryPC, BitVec.add_assoc])
  have mov := run_at ⟨11, by decide⟩ 4
    (show HasImage base c.mem from entry.image) (show c.status = .Running from entry.running) rfl
  have jmp := run_at ⟨12, by decide⟩ 3
    (show HasImage base d.mem from entry.image) (show d.status = .Running from entry.running)
    (show d.pc = base + 48 by simp [d, c, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc])
  have tail := run_tail base e rfl entry.running entry.image
    (by simpa [e, d, c, b, a, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      using entry.writable)
    (by simpa [e, d, c, b, a, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      using entry.outputCodeDisjoint)
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at load cmp br mov jmp
  have eqBr : (program base).evalInst (.bCond .CC 36) b = c := by
    rw [branch_lo base b 36 (a.readReg64 .x2) 64 rfl]
    have hp : (a.readReg64 .x2).toNat < 64 := by
      simpa [a, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using short
    simp only [show (64 : BitVec 64).toNat = 64 by decide, if_pos hp]
    simp [c, b, a, State.advancePC, State.writeReg64, State.setPState, entry.entryPC, BitVec.add_assoc]
  have eqJmp : (program base).evalInst (.b 16) d = e := by
    rw [jump]
    simp [e, d, c, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
  rw [load, load_input _ _ entry.readable]
  change ∃ t, (run (program base) 7 a).map _ = _ ∧ _
  rw [cmp, compare_imm]
  change ∃ t, ((run (program base) 6 b).map _).map _ = _ ∧ _
  rw [br, eqBr, mov, movz_effect]
  change ∃ t, ((((run (program base) 4 d).map _).map _).map _).map _ = _ ∧ _
  rw [jmp, eqJmp, tail]
  refine ⟨((e.setMem (e.mem.write64 (e.readReg64 .x1) (e.readReg64 .x2))).writeReg64 .x0 0).setPC
    (e.readReg64 .lr), ?_, ?_⟩
  · have count : fuel s = 8 := by simp [fuel, short]
    simp only [expectedTrace, count, if_pos rfl]
    simp [observe, e, d, c, b, a, evalAddrMode, MemWidth.bytes,
      State.advancePC, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
  · simp [finished, e, d, c, b, a, State.advancePC, State.setPC, State.setPState,
      State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, entry.running]
    intro i i0 i2 i3
    simp [i0, i2]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem second_path (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 64)
    (h2 : (s.mem.read64 (s.readReg64 .x0)).toNat < 16384) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧ finished s t 2 ∧ t.vregs = s.vregs := by
  simp only [final, fuel, h1, h2, if_true, if_false]
  let s1 := (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC
  let s2 := (s1.setPState (compareFlags (s1.readReg64 .x2) 64)).advancePC
  let s3 := s2.advancePC
  let s4 := (s3.writeReg64 .x3 16384).advancePC
  let s5 := (s4.setPState (compareFlags (s4.readReg64 .x2) (s4.readReg64 .x3))).advancePC
  let s6 := s5.setPC (base + 52)
  let s7 := (s6.writeReg64 .x2 2).advancePC
  let s8 := s7.setPC (base + 64)
  have site0 := run_at ⟨0, by decide⟩ 10
    (show HasImage base s.mem from entry.image)
    (show s.status = .Running from entry.running)
    (show s.pc = base + 0 by simpa using entry.entryPC)
  have site1 := run_at ⟨1, by decide⟩ 9
    (show HasImage base s1.mem from entry.image)
    (show s1.status = .Running from entry.running)
    (show s1.pc = base + 4 by simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site2 := run_at ⟨2, by decide⟩ 8
    (show HasImage base s2.mem from entry.image)
    (show s2.status = .Running from entry.running)
    (show s2.pc = base + 8 by simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch2 : (program base).evalInst (.bCond .CC 36) s2 = s3 := by
    rw [branch_lo base s2 36 (s1.readReg64 .x2) 64 rfl]
    have comparison : ¬ (s1.readReg64 .x2).toNat < (64 : BitVec 64).toNat := by
      simpa [s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h1
    exact (if_neg comparison).trans (by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site3 := run_at ⟨3, by decide⟩ 7
    (show HasImage base s3.mem from entry.image)
    (show s3.status = .Running from entry.running)
    (show s3.pc = base + 12 by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov3 : (program base).evalInst (.moveWide .W64 .MOVZ .x3 16384 0) s3 = s4 := by rfl
  have site4 := run_at ⟨4, by decide⟩ 6
    (show HasImage base s4.mem from entry.image)
    (show s4.status = .Running from entry.running)
    (show s4.pc = base + 16 by simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site5 := run_at ⟨5, by decide⟩ 5
    (show HasImage base s5.mem from entry.image)
    (show s5.status = .Running from entry.running)
    (show s5.pc = base + 20 by simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch5 : (program base).evalInst (.bCond .CC 32) s5 = s6 := by
    rw [branch_lo base s5 32 (s4.readReg64 .x2) (s4.readReg64 .x3) rfl]
    have comparison : (s4.readReg64 .x2).toNat < (s4.readReg64 .x3).toNat := by
      simpa [s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h2
    exact (if_pos comparison).trans (by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site6 := run_at ⟨13, by decide⟩ 4
    (show HasImage base s6.mem from entry.image)
    (show s6.status = .Running from entry.running)
    (show s6.pc = base + 52 by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov6 : (program base).evalInst (.moveWide .W64 .MOVZ .x2 2 0) s6 = s7 := by rfl
  have site7 := run_at ⟨14, by decide⟩ 3
    (show HasImage base s7.mem from entry.image)
    (show s7.status = .Running from entry.running)
    (show s7.pc = base + 56 by simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have jump7 : (program base).evalInst (.b 8) s7 = s8 := by
    rw [jump]
    simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]
  have tail := run_tail base s8
    (by simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]) entry.running entry.image
    (by simpa [s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.writable)
    (by simpa [s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.outputCodeDisjoint)
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at site0 site1 site2 site3 site4 site5 site6 site7
  rw [site0, load_input _ _ entry.readable]
  rw [site1, compare_imm]
  rw [site2, branch2]
  rw [site3, mov3]
  rw [site4, compare_reg]
  rw [site5, branch5]
  rw [site6, mov6]
  rw [site7, jump7]
  rw [tail]
  refine ⟨((s8.setMem (s8.mem.write64 (s8.readReg64 .x1) (s8.readReg64 .x2))).writeReg64 .x0 0).setPC
    (s8.readReg64 .lr), ?_, ?_⟩
  · have count : fuel s = 11 := by simp [fuel, h1, h2]
    simp only [expectedTrace, count]
    simp [observe, s8, s7, s6, s5, s4, s3, s2, s1, evalAddrMode, MemWidth.bytes,
      State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc, State.readReg64, RegFile.read, RegFile.write]
  · simp [finished, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState,
      State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, entry.running]
    intro i i0 i2 i3
    simp [i0, i2, i3]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem third_path (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 64)
    (h2 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 16384)
    (h3 : (s.mem.read64 (s.readReg64 .x0)).toNat < 1073741824) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧ finished s t 4 ∧ t.vregs = s.vregs := by
  simp only [final, fuel, h1, h2, h3, if_true, if_false]
  let s1 := (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC
  let s2 := (s1.setPState (compareFlags (s1.readReg64 .x2) 64)).advancePC
  let s3 := s2.advancePC
  let s4 := (s3.writeReg64 .x3 16384).advancePC
  let s5 := (s4.setPState (compareFlags (s4.readReg64 .x2) (s4.readReg64 .x3))).advancePC
  let s6 := s5.advancePC
  let s7 := (s6.writeReg64 .x3 1073741824).advancePC
  let s8 := (s7.setPState (compareFlags (s7.readReg64 .x2) (s7.readReg64 .x3))).advancePC
  let s9 := s8.setPC (base + 60)
  let s10 := (s9.writeReg64 .x2 4).advancePC
  have site0 := run_at ⟨0, by decide⟩ 12
    (show HasImage base s.mem from entry.image)
    (show s.status = .Running from entry.running)
    (show s.pc = base + 0 by simpa using entry.entryPC)
  have site1 := run_at ⟨1, by decide⟩ 11
    (show HasImage base s1.mem from entry.image)
    (show s1.status = .Running from entry.running)
    (show s1.pc = base + 4 by simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site2 := run_at ⟨2, by decide⟩ 10
    (show HasImage base s2.mem from entry.image)
    (show s2.status = .Running from entry.running)
    (show s2.pc = base + 8 by simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch2 : (program base).evalInst (.bCond .CC 36) s2 = s3 := by
    rw [branch_lo base s2 36 (s1.readReg64 .x2) 64 rfl]
    have comparison : ¬ (s1.readReg64 .x2).toNat < (64 : BitVec 64).toNat := by
      simpa [s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h1
    exact (if_neg comparison).trans (by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site3 := run_at ⟨3, by decide⟩ 9
    (show HasImage base s3.mem from entry.image)
    (show s3.status = .Running from entry.running)
    (show s3.pc = base + 12 by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov3 : (program base).evalInst (.moveWide .W64 .MOVZ .x3 16384 0) s3 = s4 := by rfl
  have site4 := run_at ⟨4, by decide⟩ 8
    (show HasImage base s4.mem from entry.image)
    (show s4.status = .Running from entry.running)
    (show s4.pc = base + 16 by simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site5 := run_at ⟨5, by decide⟩ 7
    (show HasImage base s5.mem from entry.image)
    (show s5.status = .Running from entry.running)
    (show s5.pc = base + 20 by simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch5 : (program base).evalInst (.bCond .CC 32) s5 = s6 := by
    rw [branch_lo base s5 32 (s4.readReg64 .x2) (s4.readReg64 .x3) rfl]
    have comparison : ¬ (s4.readReg64 .x2).toNat < (s4.readReg64 .x3).toNat := by
      simpa [s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h2
    exact (if_neg comparison).trans (by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site6 := run_at ⟨6, by decide⟩ 6
    (show HasImage base s6.mem from entry.image)
    (show s6.status = .Running from entry.running)
    (show s6.pc = base + 24 by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov6 : (program base).evalInst (.moveWide .W64 .MOVZ .x3 16384 16) s6 = s7 := by rfl
  have site7 := run_at ⟨7, by decide⟩ 5
    (show HasImage base s7.mem from entry.image)
    (show s7.status = .Running from entry.running)
    (show s7.pc = base + 28 by simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site8 := run_at ⟨8, by decide⟩ 4
    (show HasImage base s8.mem from entry.image)
    (show s8.status = .Running from entry.running)
    (show s8.pc = base + 32 by simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch8 : (program base).evalInst (.bCond .CC 28) s8 = s9 := by
    rw [branch_lo base s8 28 (s7.readReg64 .x2) (s7.readReg64 .x3) rfl]
    have comparison : (s7.readReg64 .x2).toNat < (s7.readReg64 .x3).toNat := by
      simpa [s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h3
    exact (if_pos comparison).trans (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site9 := run_at ⟨15, by decide⟩ 3
    (show HasImage base s9.mem from entry.image)
    (show s9.status = .Running from entry.running)
    (show s9.pc = base + 60 by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov9 : (program base).evalInst (.moveWide .W64 .MOVZ .x2 4 0) s9 = s10 := by rfl
  have tail := run_tail base s10
    (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]) entry.running entry.image
    (by simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.writable)
    (by simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.outputCodeDisjoint)
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at site0 site1 site2 site3 site4 site5 site6 site7 site8 site9
  rw [site0, load_input _ _ entry.readable]
  rw [site1, compare_imm]
  rw [site2, branch2]
  rw [site3, mov3]
  rw [site4, compare_reg]
  rw [site5, branch5]
  rw [site6, mov6]
  rw [site7, compare_reg]
  rw [site8, branch8]
  rw [site9, mov9]
  rw [tail]
  refine ⟨((s10.setMem (s10.mem.write64 (s10.readReg64 .x1) (s10.readReg64 .x2))).writeReg64 .x0 0).setPC
    (s10.readReg64 .lr), ?_, ?_⟩
  · have count : fuel s = 13 := by simp [fuel, h1, h2, h3]
    simp only [expectedTrace, count]
    simp [observe, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, evalAddrMode, MemWidth.bytes,
      State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc, State.readReg64, RegFile.read, RegFile.write]
  · simp [finished, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState,
      State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, entry.running]
    intro i i0 i2 i3
    simp [i0, i2, i3]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem fourth_path (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 64)
    (h2 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 16384)
    (h3 : ¬ (s.mem.read64 (s.readReg64 .x0)).toNat < 1073741824) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧ finished s t 8 ∧ t.vregs = s.vregs := by
  simp only [final, fuel, h1, h2, h3, if_true, if_false]
  let s1 := (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC
  let s2 := (s1.setPState (compareFlags (s1.readReg64 .x2) 64)).advancePC
  let s3 := s2.advancePC
  let s4 := (s3.writeReg64 .x3 16384).advancePC
  let s5 := (s4.setPState (compareFlags (s4.readReg64 .x2) (s4.readReg64 .x3))).advancePC
  let s6 := s5.advancePC
  let s7 := (s6.writeReg64 .x3 1073741824).advancePC
  let s8 := (s7.setPState (compareFlags (s7.readReg64 .x2) (s7.readReg64 .x3))).advancePC
  let s9 := s8.advancePC
  let s10 := (s9.writeReg64 .x2 8).advancePC
  let s11 := s10.setPC (base + 64)
  have site0 := run_at ⟨0, by decide⟩ 13
    (show HasImage base s.mem from entry.image)
    (show s.status = .Running from entry.running)
    (show s.pc = base + 0 by simpa using entry.entryPC)
  have site1 := run_at ⟨1, by decide⟩ 12
    (show HasImage base s1.mem from entry.image)
    (show s1.status = .Running from entry.running)
    (show s1.pc = base + 4 by simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site2 := run_at ⟨2, by decide⟩ 11
    (show HasImage base s2.mem from entry.image)
    (show s2.status = .Running from entry.running)
    (show s2.pc = base + 8 by simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch2 : (program base).evalInst (.bCond .CC 36) s2 = s3 := by
    rw [branch_lo base s2 36 (s1.readReg64 .x2) 64 rfl]
    have comparison : ¬ (s1.readReg64 .x2).toNat < (64 : BitVec 64).toNat := by
      simpa [s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h1
    exact (if_neg comparison).trans (by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site3 := run_at ⟨3, by decide⟩ 10
    (show HasImage base s3.mem from entry.image)
    (show s3.status = .Running from entry.running)
    (show s3.pc = base + 12 by simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov3 : (program base).evalInst (.moveWide .W64 .MOVZ .x3 16384 0) s3 = s4 := by rfl
  have site4 := run_at ⟨4, by decide⟩ 9
    (show HasImage base s4.mem from entry.image)
    (show s4.status = .Running from entry.running)
    (show s4.pc = base + 16 by simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site5 := run_at ⟨5, by decide⟩ 8
    (show HasImage base s5.mem from entry.image)
    (show s5.status = .Running from entry.running)
    (show s5.pc = base + 20 by simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch5 : (program base).evalInst (.bCond .CC 32) s5 = s6 := by
    rw [branch_lo base s5 32 (s4.readReg64 .x2) (s4.readReg64 .x3) rfl]
    have comparison : ¬ (s4.readReg64 .x2).toNat < (s4.readReg64 .x3).toNat := by
      simpa [s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h2
    exact (if_neg comparison).trans (by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site6 := run_at ⟨6, by decide⟩ 7
    (show HasImage base s6.mem from entry.image)
    (show s6.status = .Running from entry.running)
    (show s6.pc = base + 24 by simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov6 : (program base).evalInst (.moveWide .W64 .MOVZ .x3 16384 16) s6 = s7 := by rfl
  have site7 := run_at ⟨7, by decide⟩ 6
    (show HasImage base s7.mem from entry.image)
    (show s7.status = .Running from entry.running)
    (show s7.pc = base + 28 by simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site8 := run_at ⟨8, by decide⟩ 5
    (show HasImage base s8.mem from entry.image)
    (show s8.status = .Running from entry.running)
    (show s8.pc = base + 32 by simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have branch8 : (program base).evalInst (.bCond .CC 28) s8 = s9 := by
    rw [branch_lo base s8 28 (s7.readReg64 .x2) (s7.readReg64 .x3) rfl]
    have comparison : ¬ (s7.readReg64 .x2).toNat < (s7.readReg64 .x3).toNat := by
      simpa [s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h3
    exact (if_neg comparison).trans (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have site9 := run_at ⟨9, by decide⟩ 4
    (show HasImage base s9.mem from entry.image)
    (show s9.status = .Running from entry.running)
    (show s9.pc = base + 36 by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have mov9 : (program base).evalInst (.moveWide .W64 .MOVZ .x2 8 0) s9 = s10 := by rfl
  have site10 := run_at ⟨10, by decide⟩ 3
    (show HasImage base s10.mem from entry.image)
    (show s10.status = .Running from entry.running)
    (show s10.pc = base + 40 by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
  have jump10 : (program base).evalInst (.b 24) s10 = s11 := by
    rw [jump]
    simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]
  have tail := run_tail base s11
    (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]) entry.running entry.image
    (by simpa [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.writable)
    (by simpa [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using entry.outputCodeDisjoint)
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at site0 site1 site2 site3 site4 site5 site6 site7 site8 site9 site10
  rw [site0, load_input _ _ entry.readable]
  rw [site1, compare_imm]
  rw [site2, branch2]
  rw [site3, mov3]
  rw [site4, compare_reg]
  rw [site5, branch5]
  rw [site6, mov6]
  rw [site7, compare_reg]
  rw [site8, branch8]
  rw [site9, mov9]
  rw [site10, jump10]
  rw [tail]
  refine ⟨((s11.setMem (s11.mem.write64 (s11.readReg64 .x1) (s11.readReg64 .x2))).writeReg64 .x0 0).setPC
    (s11.readReg64 .lr), ?_, ?_⟩
  · have count : fuel s = 14 := by simp [fuel, h1, h2, h3]
    simp only [expectedTrace, count]
    simp [observe, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, evalAddrMode, MemWidth.bytes,
      State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc, State.readReg64, RegFile.read, RegFile.write]
  · simp [finished, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState,
      State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, entry.running]
    intro i i0 i2 i3
    simp [i0, i2, i3]

theorem executionWithVectors (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧
      finished s t (BitVec.ofNat 64 (width (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))) entry.valueBound)) ∧ t.vregs = s.vregs := by
  by_cases h1 : (s.mem.read64 (s.readReg64 .x0)).toNat < 64
  · simpa [width_cases, h1] using short_path base s entry h1
  · by_cases h2 : (s.mem.read64 (s.readReg64 .x0)).toNat < 16384
    · simpa [width_cases, h1, h2] using second_path base s entry h1 h2
    · by_cases h3 : (s.mem.read64 (s.readReg64 .x0)).toNat < 1073741824
      · simpa [width_cases, h1, h2, h3] using third_path base s entry h1 h2 h3
      · simpa [width_cases, h1, h2, h3] using fourth_path base s entry h1 h2 h3

theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ t, final base s = some (t, expectedTrace base s) ∧
      finished s t (BitVec.ofNat 64 (width (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))) entry.valueBound)) := by
  obtain ⟨t,run,post,_⟩ := executionWithVectors base s entry
  exact ⟨t,run,post⟩

theorem termination : TerminationGuarantee := by
  intro base s entry
  obtain ⟨_, replay, _⟩ := execution base s entry
  simp [replay]

theorem reference : ReferenceGuarantee := by
  intro base s entry t trace completed
  obtain ⟨actual, replay, effect⟩ := execution base s entry
  have same : actual = t := congrArg Prod.fst (Option.some.inj (replay.symm.trans completed))
  subst t
  exact effect.1

theorem frame : FrameGuarantee := by
  intro base s entry t trace completed address outside
  rw [reference base s entry t trace completed]
  exact write64_frame _ _ _ _ outside

theorem call : CallGuarantee := by
  intro base s entry t trace completed
  obtain ⟨actual, replay, effect⟩ := execution base s entry
  have same : actual = t := congrArg Prod.fst (Option.some.inj (replay.symm.trans completed))
  subst t
  exact effect.2

theorem public_trace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ entry₁ entry₂ equiv
  obtain ⟨_, replay₁, _⟩ := execution b₁ s₁ entry₁
  obtain ⟨_, replay₂, _⟩ := execution b₂ s₂ entry₂
  obtain ⟨bases, inputs, outputs, returns, fuels⟩ := equiv
  subst b₂
  simp only [replay₁, replay₂, Option.map_some, expectedTrace, inputs, outputs, returns, fuels]

theorem equal : EqualExpected := by
  constructor <;> first | exact reference | exact frame | exact call | exact termination | exact public_trace

#print axioms equal

end Quic.Vlen.ARM64
