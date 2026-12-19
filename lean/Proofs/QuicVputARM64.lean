import Requirements.QuicVputARM64
import Proofs.QuicVputReference

namespace Quic.Vput.ARM64
open Arm64

set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x4 1 0, .addSubImm .W64 .SUBS .xzr .x3 64 false, .bCond .CC 56,
   .moveWide .W64 .MOVZ .x4 2 0, .addSubImm .W64 .SUBS .xzr .x3 4 true, .bCond .CC 40,
   .moveWide .W64 .MOVZ .x4 4 0, .moveWide .W64 .MOVZ .x5 16384 16,
   .addSubShift .W64 .SUBS .xzr .x3 .x5 .LSL 0, .bCond .CC 16,
   .moveWide .W64 .MOVZ .x4 8 0, .logicalImm .W64 .ORR .x3 .x3 0xc000000000000000,
   .b 16, .logicalImm .W64 .ORR .x3 .x3 0x80000000, .b 8,
   .logicalImm .W64 .ORR .x3 .x3 0x4000, .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x5 .x4 .LSL 0, .bCond .CC 44,
   .str .X64 .x4 (.Offset .x2 0), .addSubImm .W64 .ADD .x5 .x2 8 false,
   .addSubShift .W64 .ADD .x5 .x5 .x4 .LSL 0, .addSubImm .W64 .SUB .x5 .x5 1 false,
   .str .B8 .x3 (.Offset .x5 0), .bitfield .W64 .UBFM .x3 .x3 8 63,
   .addSubImm .W64 .SUBS .x4 .x4 1 false, .bCond .NE 0xfffffffffffffff0,
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr, .moveWide .W64 .MOVZ .x0 1 0, .ret .lr]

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
    (apart : ∀ j, j < 128 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 32 := i.isLt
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
    (apart : ∀ i j, i < 8 → j < 128 →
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

theorem load64 (base : BitVec 64) (s : State) (rd rn : Reg)
    (reg : rn ≠ .sp) (readable : s.mem.canRead (s.readReg64 rn) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false rd (.Offset rn 0)) s =
      (s.writeReg64 rd (s.mem.read64 (s.readReg64 rn))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, reg,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, State.writeReg, readable]

theorem store64 (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    (program base).evalInst (.str .X64 .x4 (.Offset .x2 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, writable]

theorem store8 (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x5) 1 = true) :
    (program base).evalInst (.str .B8 .x3 (.Offset .x5 0)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x5) ((s.readReg64 .x3).setWidth 8))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, writable]

theorem cmpFirst (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x3 64 false) s =
      (s.setPState (compareFlags (s.readReg64 .x3) 64)).advancePC := by rfl

theorem cmpSecond (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x3 4 true) s =
      (s.setPState (compareFlags (s.readReg64 .x3) 16384)).advancePC := by rfl

theorem cmpRegs (base : BitVec 64) (s : State) (lhs rhs : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr lhs rhs .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 lhs) (s.readReg64 rhs))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    State.writeReg64, evalAddSub, compareFlags]

theorem orr (base : BitVec 64) (s : State) (imm : BitVec 64) :
    (program base).evalInst (.logicalImm .W64 .ORR .x3 .x3 imm) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 ||| imm)).advancePC := by rfl

private theorem addResult (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem subResult (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

theorem addOffset (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x5 .x2 8 false) s =
      (s.writeReg64 .x5 (s.readReg64 .x2 + 8)).advancePC := by
  change (s.writeReg64 .x5 (AddWithCarry64 (s.readReg64 .x2) 8 false).1).advancePC = _
  rw [addResult]

theorem addWidth (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD .x5 .x5 .x4 .LSL 0) s =
      (s.writeReg64 .x5 (s.readReg64 .x5 + s.readReg64 .x4)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg, evalAddSub, addResult]

theorem decAddress (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB .x5 .x5 1 false) s =
      (s.writeReg64 .x5 (s.readReg64 .x5 - 1)).advancePC := by
  change (s.writeReg64 .x5 (AddWithCarry64 (s.readReg64 .x5) (~~~1#64) true).1).advancePC = _
  rw [subResult]
  rfl

theorem decWidth (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .x4 .x4 1 false) s =
      ((s.setPState (compareFlags (s.readReg64 .x4) 1)).writeReg64 .x4
        (s.readReg64 .x4 - 1)).advancePC := by
  change ((s.setPState (compareFlags (s.readReg64 .x4) 1)).writeReg64 .x4
    (AddWithCarry64 (s.readReg64 .x4) (~~~1#64) true).1).advancePC = _
  rw [subResult]
  rfl

theorem branch_more (base : BitVec 64) (s : State) (oldWidth : BitVec 64)
    (flags : s.pstate = compareFlags oldWidth 1) :
    (program base).evalInst (.bCond .NE 0xfffffffffffffff0) s =
      if oldWidth = 1#64 then s.advancePC else s.setPC (s.pc - 16) := by
  have zero : (compareFlags oldWidth 1#64).z = decide (oldWidth = 1#64) := by
    change ((AddWithCarry64 oldWidth (~~~1#64) true).1 == 0#64) = _
    rw [subResult]
    by_cases h : oldWidth = 1#64
    · simp [h]
    · have ne : oldWidth - 1#64 ≠ 0#64 := by
        intro hz
        apply h
        have := congrArg (· + 1#64) hz
        change oldWidth - 1#64 + 1#64 = 0#64 + 1#64 at this
        rwa [BitVec.sub_add_cancel, BitVec.zero_add] at this
      simp [ne, h]
  have delta : s.pc + 0xfffffffffffffff0#64 = s.pc - 16 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, zero, delta]

theorem shiftByte (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x3 .x3 8 63) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg64]

def prelude (base : BitVec 64) (s : State) (w : Nat) : List Observation :=
  let sites := if w = 1 then [1,2,3] else if w = 2 then [1,2,3,4,5,6,16] else
    if w = 4 then [1,2,3,4,5,6,7,8,9,10,14,15] else [1,2,3,4,5,6,7,8,9,10,11,12,13]
  [.fetch base, .read (s.readReg64 .x0) 8] ++
    sites.map (fun i => .fetch (base + BitVec.ofNat 64 (4 * i)))

private structure Selected (base : BitVec 64) (s t : State) (w : Nat) (v : BitVec 64) : Prop where
  pc : t.pc = base + 68
  running : t.status = s.status
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  sysTrace : t.trace = s.trace
  vectors : t.vregs = s.vregs
  valueReg : t.readReg64 .x3 = v
  widthReg : t.readReg64 .x4 = BitVec.ofNat 64 w
  capacityReg : t.readReg64 .x1 = s.readReg64 .x1
  outputReg : output t = output s
  link : t.readReg64 .lr = s.readReg64 .lr
  regs : ∀ i : BitVec 5, i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i

set_option maxHeartbeats 2000000 in
private theorem width1 (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : (value s).toNat < 64) :
    ∃ t, Selected base s t 1 (tagged (value s)) ∧ ∀ n,
      run (program base) (n + 4) s =
        (run (program base) n t).map (fun (u, trace) => (u, prelude base s 1 ++ trace)) := by
  let s1 := (s.writeReg64 .x3 (value s)).advancePC
  let s2 := (s1.writeReg64 .x4 1).advancePC
  let s3 := (s2.setPState (compareFlags (value s) 64)).advancePC
  let s4 := s3.setPC (base + 68)
  refine ⟨s4, ?_, ?_⟩
  · constructor
    all_goals simp [s4, s3, s2, s1, tagged, widthClass, h1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, output, entry.entryPC, BitVec.add_assoc]
    intro i i3 i4 i5
    simp [i3, i4, i5]
  · intro n
    have at0 := run_at ⟨0, by decide⟩ (n + 3)
      (show HasImage base s.mem from entry.image) (show s.status = .Running from entry.running)
      (show s.pc = base + BitVec.ofNat 64 0 by
        simp [State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at0
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [load64 _ _ .x3 .x0 (by decide) entry.valueReadable]
      simp [s1, value, h1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step0
    have at1 := run_at ⟨1, by decide⟩ (n + 2)
      (show HasImage base s1.mem from entry.image) (show s1.status = .Running from entry.running)
      (show s1.pc = base + BitVec.ofNat 64 4 by
        simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at1
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s2, s1, h1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step1
    have at2 := run_at ⟨2, by decide⟩ (n + 1)
      (show HasImage base s2.mem from entry.image) (show s2.status = .Running from entry.running)
      (show s2.pc = base + BitVec.ofNat 64 8 by
        simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at2
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpFirst]
      simp [s3, s2, s1, h1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step2
    have at3 := run_at ⟨3, by decide⟩ (n + 0)
      (show HasImage base s3.mem from entry.image) (show s3.status = .Running from entry.running)
      (show s3.pc = base + BitVec.ofNat 64 12 by
        simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at3
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 56 (value s) 64 (by simp [s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s4, s3, s2, s1, h1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step3
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    cases run (program base) n s4 <;>
      simp [s3, s2, s1, prelude, observe, evalAddrMode, MemWidth.bytes, State.advancePC,
        State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
private theorem width2 (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : (value s).toNat < 16384) :
    ∃ t, Selected base s t 2 (tagged (value s)) ∧ ∀ n,
      run (program base) (n + 8) s =
        (run (program base) n t).map (fun (u, trace) => (u, prelude base s 2 ++ trace)) := by
  let s1 := (s.writeReg64 .x3 (value s)).advancePC
  let s2 := (s1.writeReg64 .x4 1).advancePC
  let s3 := (s2.setPState (compareFlags (value s) 64)).advancePC
  let s4 := s3.advancePC
  let s5 := (s4.writeReg64 .x4 2).advancePC
  let s6 := (s5.setPState (compareFlags (value s) 16384)).advancePC
  let s7 := s6.setPC (base + 64)
  let s8 := (s7.writeReg64 .x3 (value s ||| 0x4000)).advancePC
  refine ⟨s8, ?_, ?_⟩
  · constructor
    all_goals simp [s8, s7, s6, s5, s4, s3, s2, s1, tagged, widthClass, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, output, entry.entryPC, BitVec.add_assoc]
    intro i i3 i4 i5
    simp [i3, i4, i5]
  · intro n
    have at0 := run_at ⟨0, by decide⟩ (n + 7)
      (show HasImage base s.mem from entry.image) (show s.status = .Running from entry.running)
      (show s.pc = base + BitVec.ofNat 64 0 by
        simp [State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at0
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [load64 _ _ .x3 .x0 (by decide) entry.valueReadable]
      simp [s1, value, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step0
    have at1 := run_at ⟨1, by decide⟩ (n + 6)
      (show HasImage base s1.mem from entry.image) (show s1.status = .Running from entry.running)
      (show s1.pc = base + BitVec.ofNat 64 4 by
        simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at1
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step1
    have at2 := run_at ⟨2, by decide⟩ (n + 5)
      (show HasImage base s2.mem from entry.image) (show s2.status = .Running from entry.running)
      (show s2.pc = base + BitVec.ofNat 64 8 by
        simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at2
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpFirst]
      simp [s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step2
    have at3 := run_at ⟨3, by decide⟩ (n + 4)
      (show HasImage base s3.mem from entry.image) (show s3.status = .Running from entry.running)
      (show s3.pc = base + BitVec.ofNat 64 12 by
        simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at3
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 56 (value s) 64 (by simp [s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s4, s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step3
    have at4 := run_at ⟨4, by decide⟩ (n + 3)
      (show HasImage base s4.mem from entry.image) (show s4.status = .Running from entry.running)
      (show s4.pc = base + BitVec.ofNat 64 16 by
        simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at4
    have step4 : (program base).evalInst (instructions[4]'(by decide)) s4 = s5 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s5, s4, s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step4
    have at5 := run_at ⟨5, by decide⟩ (n + 2)
      (show HasImage base s5.mem from entry.image) (show s5.status = .Running from entry.running)
      (show s5.pc = base + BitVec.ofNat 64 20 by
        simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at5
    have step5 : (program base).evalInst (instructions[5]'(by decide)) s5 = s6 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpSecond]
      simp [s6, s5, s4, s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step5
    have at6 := run_at ⟨6, by decide⟩ (n + 1)
      (show HasImage base s6.mem from entry.image) (show s6.status = .Running from entry.running)
      (show s6.pc = base + BitVec.ofNat 64 24 by
        simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at6
    have step6 : (program base).evalInst (instructions[6]'(by decide)) s6 = s7 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 40 (value s) 16384 (by simp [s6, s5, s4, s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s7, s6, s5, s4, s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step6
    have at7 := run_at ⟨16, by decide⟩ (n + 0)
      (show HasImage base s7.mem from entry.image) (show s7.status = .Running from entry.running)
      (show s7.pc = base + BitVec.ofNat 64 64 by
        simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at7
    have step7 : (program base).evalInst (instructions[16]'(by decide)) s7 = s8 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [orr]
      simp [s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step7
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    cases run (program base) n s8 <;>
      simp [s7, s6, s5, s4, s3, s2, s1, prelude, observe, evalAddrMode, MemWidth.bytes, State.advancePC,
        State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
private theorem width4 (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : ¬ (value s).toNat < 16384)
    (h4 : (value s).toNat < 1073741824) :
    ∃ t, Selected base s t 4 (tagged (value s)) ∧ ∀ n,
      run (program base) (n + 13) s =
        (run (program base) n t).map (fun (u, trace) => (u, prelude base s 4 ++ trace)) := by
  let s1 := (s.writeReg64 .x3 (value s)).advancePC
  let s2 := (s1.writeReg64 .x4 1).advancePC
  let s3 := (s2.setPState (compareFlags (value s) 64)).advancePC
  let s4 := s3.advancePC
  let s5 := (s4.writeReg64 .x4 2).advancePC
  let s6 := (s5.setPState (compareFlags (value s) 16384)).advancePC
  let s7 := s6.advancePC
  let s8 := (s7.writeReg64 .x4 4).advancePC
  let s9 := (s8.writeReg64 .x5 1073741824).advancePC
  let s10 := (s9.setPState (compareFlags (value s) 1073741824)).advancePC
  let s11 := s10.setPC (base + 56)
  let s12 := (s11.writeReg64 .x3 (value s ||| 0x80000000)).advancePC
  let s13 := s12.setPC (base + 68)
  refine ⟨s13, ?_, ?_⟩
  · constructor
    all_goals simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, tagged, widthClass, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, output, entry.entryPC, BitVec.add_assoc]
    intro i i3 i4 i5
    simp [i3, i4, i5]
  · intro n
    have at0 := run_at ⟨0, by decide⟩ (n + 12)
      (show HasImage base s.mem from entry.image) (show s.status = .Running from entry.running)
      (show s.pc = base + BitVec.ofNat 64 0 by
        simp [State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at0
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [load64 _ _ .x3 .x0 (by decide) entry.valueReadable]
      simp [s1, value, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step0
    have at1 := run_at ⟨1, by decide⟩ (n + 11)
      (show HasImage base s1.mem from entry.image) (show s1.status = .Running from entry.running)
      (show s1.pc = base + BitVec.ofNat 64 4 by
        simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at1
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step1
    have at2 := run_at ⟨2, by decide⟩ (n + 10)
      (show HasImage base s2.mem from entry.image) (show s2.status = .Running from entry.running)
      (show s2.pc = base + BitVec.ofNat 64 8 by
        simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at2
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpFirst]
      simp [s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step2
    have at3 := run_at ⟨3, by decide⟩ (n + 9)
      (show HasImage base s3.mem from entry.image) (show s3.status = .Running from entry.running)
      (show s3.pc = base + BitVec.ofNat 64 12 by
        simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at3
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 56 (value s) 64 (by simp [s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step3
    have at4 := run_at ⟨4, by decide⟩ (n + 8)
      (show HasImage base s4.mem from entry.image) (show s4.status = .Running from entry.running)
      (show s4.pc = base + BitVec.ofNat 64 16 by
        simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at4
    have step4 : (program base).evalInst (instructions[4]'(by decide)) s4 = s5 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step4
    have at5 := run_at ⟨5, by decide⟩ (n + 7)
      (show HasImage base s5.mem from entry.image) (show s5.status = .Running from entry.running)
      (show s5.pc = base + BitVec.ofNat 64 20 by
        simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at5
    have step5 : (program base).evalInst (instructions[5]'(by decide)) s5 = s6 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpSecond]
      simp [s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step5
    have at6 := run_at ⟨6, by decide⟩ (n + 6)
      (show HasImage base s6.mem from entry.image) (show s6.status = .Running from entry.running)
      (show s6.pc = base + BitVec.ofNat 64 24 by
        simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at6
    have step6 : (program base).evalInst (instructions[6]'(by decide)) s6 = s7 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 40 (value s) 16384 (by simp [s6, s5, s4, s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step6
    have at7 := run_at ⟨7, by decide⟩ (n + 5)
      (show HasImage base s7.mem from entry.image) (show s7.status = .Running from entry.running)
      (show s7.pc = base + BitVec.ofNat 64 28 by
        simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at7
    have step7 : (program base).evalInst (instructions[7]'(by decide)) s7 = s8 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step7
    have at8 := run_at ⟨8, by decide⟩ (n + 4)
      (show HasImage base s8.mem from entry.image) (show s8.status = .Running from entry.running)
      (show s8.pc = base + BitVec.ofNat 64 32 by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at8
    have step8 : (program base).evalInst (instructions[8]'(by decide)) s8 = s9 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step8
    have at9 := run_at ⟨9, by decide⟩ (n + 3)
      (show HasImage base s9.mem from entry.image) (show s9.status = .Running from entry.running)
      (show s9.pc = base + BitVec.ofNat 64 36 by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at9
    have step9 : (program base).evalInst (instructions[9]'(by decide)) s9 = s10 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpRegs]
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step9
    have at10 := run_at ⟨10, by decide⟩ (n + 2)
      (show HasImage base s10.mem from entry.image) (show s10.status = .Running from entry.running)
      (show s10.pc = base + BitVec.ofNat 64 40 by
        simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at10
    have step10 : (program base).evalInst (instructions[10]'(by decide)) s10 = s11 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 16 (value s) 1073741824 (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step10
    have at11 := run_at ⟨14, by decide⟩ (n + 1)
      (show HasImage base s11.mem from entry.image) (show s11.status = .Running from entry.running)
      (show s11.pc = base + BitVec.ofNat 64 56 by
        simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at11
    have step11 : (program base).evalInst (instructions[14]'(by decide)) s11 = s12 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [orr]
      simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step11
    have at12 := run_at ⟨15, by decide⟩ (n + 0)
      (show HasImage base s12.mem from entry.image) (show s12.status = .Running from entry.running)
      (show s12.pc = base + BitVec.ofNat 64 60 by
        simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at12
    have step12 : (program base).evalInst (instructions[15]'(by decide)) s12 = s13 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [jump]
      simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step12
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    rw [at8, step8]
    rw [at9, step9]
    rw [at10, step10]
    rw [at11, step11]
    rw [at12, step12]
    cases run (program base) n s13 <;>
      simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, prelude, observe, evalAddrMode, MemWidth.bytes, State.advancePC,
        State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
private theorem width8 (base : BitVec 64) (s : State) (entry : Entry base s)
    (h1 : ¬ (value s).toNat < 64)
    (h2 : ¬ (value s).toNat < 16384)
    (h4 : ¬ (value s).toNat < 1073741824) :
    ∃ t, Selected base s t 8 (tagged (value s)) ∧ ∀ n,
      run (program base) (n + 14) s =
        (run (program base) n t).map (fun (u, trace) => (u, prelude base s 8 ++ trace)) := by
  let s1 := (s.writeReg64 .x3 (value s)).advancePC
  let s2 := (s1.writeReg64 .x4 1).advancePC
  let s3 := (s2.setPState (compareFlags (value s) 64)).advancePC
  let s4 := s3.advancePC
  let s5 := (s4.writeReg64 .x4 2).advancePC
  let s6 := (s5.setPState (compareFlags (value s) 16384)).advancePC
  let s7 := s6.advancePC
  let s8 := (s7.writeReg64 .x4 4).advancePC
  let s9 := (s8.writeReg64 .x5 1073741824).advancePC
  let s10 := (s9.setPState (compareFlags (value s) 1073741824)).advancePC
  let s11 := s10.advancePC
  let s12 := (s11.writeReg64 .x4 8).advancePC
  let s13 := (s12.writeReg64 .x3 (value s ||| 0xc000000000000000)).advancePC
  let s14 := s13.setPC (base + 68)
  refine ⟨s14, ?_, ?_⟩
  · constructor
    all_goals simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, tagged, widthClass, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, output, entry.entryPC, BitVec.add_assoc]
    intro i i3 i4 i5
    simp [i3, i4, i5]
  · intro n
    have at0 := run_at ⟨0, by decide⟩ (n + 13)
      (show HasImage base s.mem from entry.image) (show s.status = .Running from entry.running)
      (show s.pc = base + BitVec.ofNat 64 0 by
        simp [State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at0
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [load64 _ _ .x3 .x0 (by decide) entry.valueReadable]
      simp [s1, value, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step0
    have at1 := run_at ⟨1, by decide⟩ (n + 12)
      (show HasImage base s1.mem from entry.image) (show s1.status = .Running from entry.running)
      (show s1.pc = base + BitVec.ofNat 64 4 by
        simp [s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at1
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step1
    have at2 := run_at ⟨2, by decide⟩ (n + 11)
      (show HasImage base s2.mem from entry.image) (show s2.status = .Running from entry.running)
      (show s2.pc = base + BitVec.ofNat 64 8 by
        simp [s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at2
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpFirst]
      simp [s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step2
    have at3 := run_at ⟨3, by decide⟩ (n + 10)
      (show HasImage base s3.mem from entry.image) (show s3.status = .Running from entry.running)
      (show s3.pc = base + BitVec.ofNat 64 12 by
        simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at3
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 56 (value s) 64 (by simp [s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step3
    have at4 := run_at ⟨4, by decide⟩ (n + 9)
      (show HasImage base s4.mem from entry.image) (show s4.status = .Running from entry.running)
      (show s4.pc = base + BitVec.ofNat 64 16 by
        simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at4
    have step4 : (program base).evalInst (instructions[4]'(by decide)) s4 = s5 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step4
    have at5 := run_at ⟨5, by decide⟩ (n + 8)
      (show HasImage base s5.mem from entry.image) (show s5.status = .Running from entry.running)
      (show s5.pc = base + BitVec.ofNat 64 20 by
        simp [s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at5
    have step5 : (program base).evalInst (instructions[5]'(by decide)) s5 = s6 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpSecond]
      simp [s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step5
    have at6 := run_at ⟨6, by decide⟩ (n + 7)
      (show HasImage base s6.mem from entry.image) (show s6.status = .Running from entry.running)
      (show s6.pc = base + BitVec.ofNat 64 24 by
        simp [s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at6
    have step6 : (program base).evalInst (instructions[6]'(by decide)) s6 = s7 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 40 (value s) 16384 (by simp [s6, s5, s4, s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step6
    have at7 := run_at ⟨7, by decide⟩ (n + 6)
      (show HasImage base s7.mem from entry.image) (show s7.status = .Running from entry.running)
      (show s7.pc = base + BitVec.ofNat 64 28 by
        simp [s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at7
    have step7 : (program base).evalInst (instructions[7]'(by decide)) s7 = s8 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step7
    have at8 := run_at ⟨8, by decide⟩ (n + 5)
      (show HasImage base s8.mem from entry.image) (show s8.status = .Running from entry.running)
      (show s8.pc = base + BitVec.ofNat 64 32 by
        simp [s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at8
    have step8 : (program base).evalInst (instructions[8]'(by decide)) s8 = s9 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step8
    have at9 := run_at ⟨9, by decide⟩ (n + 4)
      (show HasImage base s9.mem from entry.image) (show s9.status = .Running from entry.running)
      (show s9.pc = base + BitVec.ofNat 64 36 by
        simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at9
    have step9 : (program base).evalInst (instructions[9]'(by decide)) s9 = s10 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [cmpRegs]
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step9
    have at10 := run_at ⟨10, by decide⟩ (n + 3)
      (show HasImage base s10.mem from entry.image) (show s10.status = .Running from entry.running)
      (show s10.pc = base + BitVec.ofNat 64 40 by
        simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at10
    have step10 : (program base).evalInst (instructions[10]'(by decide)) s10 = s11 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [branch_lo _ _ 16 (value s) 1073741824 (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, value, RegFile.read, RegFile.write, State.readReg64, State.setPC, State.setPState, State.advancePC, State.writeReg64])]
      simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step10
    have at11 := run_at ⟨11, by decide⟩ (n + 2)
      (show HasImage base s11.mem from entry.image) (show s11.status = .Running from entry.running)
      (show s11.pc = base + BitVec.ofNat 64 44 by
        simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at11
    have step11 : (program base).evalInst (instructions[11]'(by decide)) s11 = s12 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [movz_effect]
      simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step11
    have at12 := run_at ⟨12, by decide⟩ (n + 1)
      (show HasImage base s12.mem from entry.image) (show s12.status = .Running from entry.running)
      (show s12.pc = base + BitVec.ofNat 64 48 by
        simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at12
    have step12 : (program base).evalInst (instructions[12]'(by decide)) s12 = s13 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [orr]
      simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step12
    have at13 := run_at ⟨13, by decide⟩ (n + 0)
      (show HasImage base s13.mem from entry.image) (show s13.status = .Running from entry.running)
      (show s13.pc = base + BitVec.ofNat 64 52 by
        simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at13
    have step13 : (program base).evalInst (instructions[13]'(by decide)) s13 = s14 := by
      simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [jump]
      simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h1, h2, h4, State.advancePC, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, entry.entryPC, BitVec.add_assoc]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at step13
    rw [at0, step0]
    rw [at1, step1]
    rw [at2, step2]
    rw [at3, step3]
    rw [at4, step4]
    rw [at5, step5]
    rw [at6, step6]
    rw [at7, step7]
    rw [at8, step8]
    rw [at9, step9]
    rw [at10, step10]
    rw [at11, step11]
    rw [at12, step12]
    rw [at13, step13]
    cases run (program base) n s14 <;>
      simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, prelude, observe, evalAddrMode, MemWidth.bytes, State.advancePC,
        State.setPC, State.setPState, State.writeReg64, entry.entryPC, BitVec.add_assoc]

private def fallsThrough (s : State) (base : BitVec 64) (n : Nat) : State :=
  s.setPC (base + if n = 0 then 112 else 92)

private def batchState (base out : BitVec 64) (s : State) (n : Nat) : State :=
  fallsThrough
    (s.setMem (s.mem.write8 (wireAddress out n) ((s.readReg64 .x3).setWidth 8))
      |>.writeReg64 .x5 (wireAddress out n)
      |>.writeReg64 .x3 (s.readReg64 .x3 >>> 8)
      |>.writeReg64 .x4 (BitVec.ofNat 64 n)
      |>.setPState (compareFlags (s.readReg64 .x4) 1)) base n

def batchTrace (base out : BitVec 64) (n : Nat) : List Observation :=
  [.fetch (base + 92), .fetch (base + 96), .write (wireAddress out n) 1,
   .fetch (base + 100), .fetch (base + 104), .fetch (base + 108)]

private theorem cursor_step (out : BitVec 64) (n : Nat) :
    wireAddress out (n + 1) - 1#64 = wireAddress out n := by
  unfold wireAddress
  rw [← Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

set_option maxHeartbeats 2000000 in
private theorem runBatch (base out : BitVec 64) (s : State) (n fuel : Nat)
    (small : n < 8) (pc : s.pc = base + 92) (live : s.status = .Running)
    (image : HasImage base s.mem) (cursor : s.readReg64 .x5 = wireAddress out (n + 1))
    (count : s.readReg64 .x4 = BitVec.ofNat 64 (n + 1))
    (writable : s.mem.canWrite (wireAddress out n) 1 = true)
    (apart : ∀ j < 128, wireAddress out n ≠ base + BitVec.ofNat 64 j) :
    run (program base) (fuel + 5) s =
      (run (program base) fuel (batchState base out s n)).map
        (fun (t, trace) => (t, batchTrace base out n ++ trace)) := by
  let a := (s.writeReg64 .x5 (wireAddress out n)).advancePC
  let b := (a.setMem (s.mem.write8 (wireAddress out n) ((s.readReg64 .x3).setWidth 8))).advancePC
  let c := (b.writeReg64 .x3 (s.readReg64 .x3 >>> 8)).advancePC
  let d := ((c.setPState (compareFlags (s.readReg64 .x4) 1)).writeReg64 .x4 (BitVec.ofNat 64 n)).advancePC
  have image' := preserveImage image apart ((s.readReg64 .x3).setWidth 8)
  have at23 := run_at ⟨23, by decide⟩ (fuel + 4) image live pc
  have at24 := run_at ⟨24, by decide⟩ (fuel + 3)
    (show HasImage base a.mem from image) (show a.status = .Running from live)
    (show a.pc = base + 96 by simp [a, State.writeReg64, State.advancePC, pc, BitVec.add_assoc])
  have at25 := run_at ⟨25, by decide⟩ (fuel + 2)
    (show HasImage base b.mem from image') (show b.status = .Running from live)
    (show b.pc = base + 100 by simp [a, b, State.writeReg64, State.advancePC, State.setMem, pc, BitVec.add_assoc])
  have at26 := run_at ⟨26, by decide⟩ (fuel + 1)
    (show HasImage base c.mem from image') (show c.status = .Running from live)
    (show c.pc = base + 104 by simp [a, b, c, State.writeReg64, State.advancePC, State.setMem, pc, BitVec.add_assoc])
  have at27 := run_at ⟨27, by decide⟩ fuel
    (show HasImage base d.mem from image') (show d.status = .Running from live)
    (show d.pc = base + 108 by simp [a, b, c, d, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, pc, BitVec.add_assoc])
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at23 at24 at25 at26 at27
  have ea : (program base).evalInst (.addSubImm .W64 .SUB .x5 .x5 1 false) s = a := by
    rw [decAddress, cursor]
    change (s.writeReg64 .x5 (wireAddress out (n + 1) - 1#64)).advancePC = a
    rw [cursor_step]
  have acursor : a.readReg64 .x5 = wireAddress out n := by
    simp [a, State.writeReg64, State.advancePC, State.readReg64, RegFile.write, RegFile.read]
  have eb : (program base).evalInst (.str .B8 .x3 (.Offset .x5 0)) a = b := by
    rw [store8 _ _ (by change s.mem.canWrite (a.readReg64 .x5) 1 = true; rwa [acursor])]
    simp [a, b, State.writeReg64, State.advancePC, State.readReg64, RegFile.write, RegFile.read]
  have ec : (program base).evalInst (.bitfield .W64 .UBFM .x3 .x3 8 63) b = c := by
    rw [shiftByte]
    simp [a, b, c, State.writeReg64, State.advancePC, State.readReg64, State.setMem, RegFile.write, RegFile.read]
  have ed : (program base).evalInst (.addSubImm .W64 .SUBS .x4 .x4 1 false) c = d := by
    have cc : c.readReg64 .x4 = s.readReg64 .x4 := by
      simp [a, b, c, State.writeReg64, State.advancePC, State.readReg64, State.setMem,
        RegFile.write, RegFile.read]
    have sub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [decWidth, cc, count]
    change ((c.setPState (compareFlags (BitVec.ofNat 64 (n + 1)) 1)).writeReg64 .x4
      (BitVec.ofNat 64 (n + 1) - 1#64)).advancePC = d
    rw [sub, ← count]
  have ee : (program base).evalInst (.bCond .NE 0xfffffffffffffff0) d = batchState base out s n := by
    rw [branch_more _ _ (s.readReg64 .x4) rfl]
    have one : s.readReg64 .x4 = 1#64 ↔ n = 0 := by
      rw [count, ← BitVec.toNat_inj]
      simp [Nat.mod_eq_of_lt (by omega : n + 1 < 2^64)]
    by_cases zero : n = 0 <;> simp [one, zero, batchState, fallsThrough, a, b, c, d, State.writeReg64, State.advancePC,
      State.setMem, State.setPState, State.setPC, pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rw [at23, ea, at24, eb, at25, ec, at26, ed, at27, ee]
  cases run (program base) fuel (batchState base out s n) <;>
    simp [batchTrace, observe, evalAddrMode, MemWidth.bytes, a, b, c, d, State.writeReg64, State.advancePC,
      State.setMem, State.setPState, State.setPC, State.readReg64, RegFile.read, RegFile.write,
      pc, BitVec.add_assoc]

private def retState (s : State) (code : BitVec 64) : State :=
  (s.writeReg64 .x0 code).setPC (s.readReg64 .lr)

private def retTrace (s : State) : List Observation :=
  [.fetch s.pc, .fetch (s.pc + 4), .returnTo (s.readReg64 .lr)]

private theorem runRet (base : BitVec 64) (s : State) (code : BitVec 16)
    (atReturn : (s.pc = base + 112 ∧ code = 0) ∨ (s.pc = base + 120 ∧ code = 1))
    (live : s.status = .Running) (image : HasImage base s.mem) :
    run (program base) 2 s = some (retState s (code.zeroExtend 64), retTrace s) := by
  rcases atReturn with ⟨pc, rfl⟩ | ⟨pc, rfl⟩
  · have w := run_at ⟨28, by decide⟩ 1 image live pc
    let q := (s.writeReg64 .x0 0).advancePC
    have r := run_at ⟨29, by decide⟩ 0 (show HasImage base q.mem from image)
      (show q.status = .Running from live)
      (show q.pc = base + 116 by simp [q, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at w r
    rw [w, movz_effect]
    change (run (program base) 1 q).map _ = _
    rw [r, ret]
    simp [q, run, retState, retTrace, observe, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  · have w := run_at ⟨30, by decide⟩ 1 image live pc
    let q := (s.writeReg64 .x0 1).advancePC
    have r := run_at ⟨31, by decide⟩ 0 (show HasImage base q.mem from image)
      (show q.status = .Running from live)
      (show q.pc = base + 124 by simp [q, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at w r
    rw [w, movz_effect]
    change (run (program base) 1 q).map _ = _
    rw [r, ret]
    simp [q, run, retState, retTrace, observe, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.read, RegFile.write]

private def encodeStores (m : Memory) (out : BitVec 64) : Nat → BitVec 64 → Memory
  | 0, _ => m
  | n + 1, v => encodeStores (m.write8 (wireAddress out n) (v.setWidth 8)) out n (v >>> 8)

def encodeTrace (base out target : BitVec 64) : Nat → List Observation
  | 0 => [.fetch (base + 112), .fetch (base + 116), .returnTo target]
  | n + 1 => batchTrace base out n ++ encodeTrace base out target n

private structure Returned (s t : State) (status : BitVec 64) (memory : Memory) : Prop where
  result : t.readReg64 .x0 = status
  memory : t.mem = memory
  pc : t.pc = s.readReg64 .lr
  running : t.status = s.status
  stack : t.sp = s.sp
  effects : t.trace = s.trace
  vectors : t.vregs = s.vregs
  regs : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i

private theorem return_frame (s : State) (status : BitVec 64) :
    Returned s (retState s status) status s.mem := by
  constructor <;> simp [retState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  intro i h0 h3 h4 h5
  simp [h0]

private theorem runEncode (base out : BitVec 64) (n : Nat) (s : State)
    (small : n ≤ 8) (pc : s.pc = base + if n = 0 then 112 else 92) (live : s.status = .Running)
    (image : HasImage base s.mem) (cursor : s.readReg64 .x5 = wireAddress out n)
    (count : s.readReg64 .x4 = BitVec.ofNat 64 n)
    (writable : ∀ i < n, s.mem.canWrite (wireAddress out i) 1 = true)
    (apart : ∀ i < n, ∀ j < 128, wireAddress out i ≠ base + BitVec.ofNat 64 j) :
    ∃ t, run (program base) (2 + 5 * n) s = some (t, encodeTrace base out (s.readReg64 .lr) n) ∧
      Returned s t 0 (encodeStores s.mem out n (s.readReg64 .x3)) := by
  induction n generalizing s with
  | zero =>
    refine ⟨retState s 0, ?_, return_frame s 0⟩
    have returned := runRet base s 0 (.inl ⟨pc, rfl⟩) live image
    simpa [encodeTrace, retTrace, pc, BitVec.add_assoc] using returned
  | succ n ih =>
    let b := batchState base out s n
    have hb : n < 8 := by omega
    have mem : b.mem = s.mem.write8 (wireAddress out n) ((s.readReg64 .x3).setWidth 8) := rfl
    have link : b.readReg64 .lr = s.readReg64 .lr := by
      simp [b, batchState, fallsThrough, State.setPC, State.setMem, State.writeReg64, State.readReg64,
        State.setPState, RegFile.read, RegFile.write]
    have valueReg : b.readReg64 .x3 = s.readReg64 .x3 >>> 8 := by
      simp [b, batchState, fallsThrough, State.setPC, State.setMem, State.writeReg64, State.readReg64,
        State.setPState, RegFile.read, RegFile.write]
    have smaller := ih b (by omega) rfl live
      (by rw [mem]; exact preserveImage image (apart n (by omega)) _)
      (by simp [b, batchState, fallsThrough, State.setPC, State.setMem, State.writeReg64, State.readReg64,
        State.setPState, RegFile.read, RegFile.write])
      (by simp [b, batchState, fallsThrough, State.setPC, State.setMem, State.writeReg64, State.readReg64,
        State.setPState, RegFile.read, RegFile.write])
      (by
        intro i hi
        have ne : wireAddress out i ≠ wireAddress out n := by
          unfold wireAddress
          intro same
          have same := congrArg (· - out) same
          have same' : BitVec.ofNat 64 (8 + i) = BitVec.ofNat 64 (8 + n) := by
            change (out + _) - out = (out + _) - out at same
            simpa only [BitVec.add_comm out, BitVec.add_sub_cancel] using same
          have eq := congrArg BitVec.toNat same'
          simp [Nat.mod_eq_of_lt (by omega : 8 + i < 2^64), Nat.mod_eq_of_lt (by omega : 8 + n < 2^64)] at eq
          omega
        rw [mem]
        simpa [Memory.canWrite, Memory.allPerm, Memory.perm, Memory.write8, ne] using writable i (by omega))
      (fun i hi j hj => apart i (by omega) j hj)
    obtain ⟨t, exec, frame⟩ := smaller
    refine ⟨t, ?_, ?_⟩
    · have execBatch := runBatch base out s n (2 + 5 * n) hb (by simpa using pc) live image cursor count
        (writable n (by omega)) (apart n (by omega))
      rw [show 2 + 5 * (n + 1) = 2 + 5 * n + 5 by omega, execBatch]
      change (run (program base) (2 + 5 * n) b).map _ = _
      rw [exec, link]
      rfl
    · refine ⟨frame.result, ?_, frame.pc.trans link, frame.running, frame.stack, frame.effects, frame.vectors, ?_⟩
      · rw [frame.memory, mem, valueReg]
        rfl
      · intro i h0 h3 h4 h5
        change i ≠ 3#5 at h3
        change i ≠ 4#5 at h4
        change i ≠ 5#5 at h5
        rw [frame.regs i h0 h3 h4 h5]
        simp [b, batchState, fallsThrough, State.setPC, State.setMem, State.writeReg64,
          State.setPState, RegFile.read, RegFile.write, h3, h4, h5]

private theorem slice_ok (m : Memory) (perm : Option Perm → Bool) (base : BitVec 64)
    {n off span : Nat} (total : m.allPerm perm base n = true) (bound : off + span ≤ n) :
    m.allPerm perm (base + BitVec.ofNat 64 off) span = true := by
  induction n generalizing base off span with
  | zero =>
    have zero : span = 0 := by omega
    simp [zero, Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true] at total
    cases off with
    | zero =>
      cases span with
      | zero => rfl
      | succ span =>
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Memory.allPerm, total.1, Bool.true_and]
        simpa using ih (base + 1#64) total.2 (off := 0) (by omega : 0 + span ≤ n)
    | succ off =>
      have next : base + BitVec.ofNat 64 (off + 1) = base + 1#64 + BitVec.ofNat 64 off := by
        rw [BitVec.ofNat_add]; ac_rfl
      rw [next]
      exact ih (base + 1#64) total.2 (by omega)

private theorem off_ne (base : BitVec 64) {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (ne : a ≠ b) : base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro eq
  have eq := congrArg (fun x => x - base) eq
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at eq
  have := congrArg BitVec.toNat eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this)

private theorem wire_disjoint (out : BitVec 64) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    wireAddress out i ≠ out + BitVec.ofNat 64 j :=
  off_ne out (by omega) (by omega) (by omega)

private theorem memory64_cells (m : Memory) (out v a : BitVec 64)
    (away : ∀ i < 8, a ≠ out + BitVec.ofNat 64 i) :
    (m.write64 out v).cells a = m.cells a := by
  have atByte (m' : Memory) (i : Nat) (hi : i < 8) (b : BitVec 8) :
      (m'.write8 (out + BitVec.ofNat 64 i) b).cells a = m'.cells a := by
    simp [Memory.write8, away i hi]
  unfold Memory.write64
  rw [atByte _ 7 (by decide), atByte _ 6 (by decide), atByte _ 5 (by decide),
    atByte _ 4 (by decide), atByte _ 3 (by decide), atByte _ 2 (by decide),
    atByte _ 1 (by decide), atByte _ 0 (by decide)]

def capacityTrace (base cap : BitVec 64) : List Observation :=
  [.fetch (base + 68), .read cap 8, .fetch (base + 72), .fetch (base + 76)]

def launchTrace (base out : BitVec 64) : List Observation :=
  [.fetch (base + 80), .write out 8, .fetch (base + 84), .fetch (base + 88)]

private theorem capacityCheck (base : BitVec 64) (s : State) (w fuel : Nat)
    (sm : w ≤ 8) (pc : s.pc = base + 68) (live : s.status = .Running)
    (image : HasImage base s.mem) (count : s.readReg64 .x4 = BitVec.ofNat 64 w)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    let q := ((s.writeReg64 .x5 (available s)).setPState
      (compareFlags (available s) (BitVec.ofNat 64 w))).setPC
        (base + if (available s).toNat < w then 120 else 80)
    run (program base) (fuel + 3) s =
      (run (program base) fuel q).map
        (fun (t, trace) => (t, capacityTrace base (s.readReg64 .x1) ++ trace)) := by
  dsimp only
  let a := (s.writeReg64 .x5 (available s)).advancePC
  let b := (a.setPState (compareFlags (available s) (BitVec.ofNat 64 w))).advancePC
  let q := ((s.writeReg64 .x5 (available s)).setPState
    (compareFlags (available s) (BitVec.ofNat 64 w))).setPC
      (base + if (available s).toNat < w then 120 else 80)
  have at17 := run_at ⟨17, by decide⟩ (fuel + 2) image live pc
  have at18 := run_at ⟨18, by decide⟩ (fuel + 1)
    (show HasImage base a.mem from image) (show a.status = .Running from live)
    (show a.pc = base + 72 by simp [a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
  have at19 := run_at ⟨19, by decide⟩ fuel
    (show HasImage base b.mem from image) (show b.status = .Running from live)
    (show b.pc = base + 76 by simp [a, b, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc])
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at17 at18 at19
  have e1 : (program base).evalInst (.ldr .W64 .X64 false .x5 (.Offset .x1 0)) s = a := by
    rw [load64 _ _ _ _ (by decide) readable]
    rfl
  have e2 : (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x5 .x4 .LSL 0) a = b := by
    rw [cmpRegs]
    have width : a.readReg64 .x4 = BitVec.ofNat 64 w := by
      change a.readReg64 .x4 = _
      simpa [a, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
        using count
    rw [width]
    simp [a, b, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have e3 : (program base).evalInst (.bCond .CC 44) b = q := by
    rw [branch_lo _ _ _ (available s) (BitVec.ofNat 64 w) rfl]
    have cut : (BitVec.ofNat 64 w).toNat = w := by simp [Nat.mod_eq_of_lt (by omega : w < 2^64)]
    rw [cut]
    by_cases short : (available s).toNat < w <;>
      simp [a, b, q, short, State.advancePC, State.setPC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  rw [at17, e1, at18, e2, at19, e3]
  cases run (program base) fuel q <;>
    simp [capacityTrace, a, b, q, observe, evalAddrMode, MemWidth.bytes, State.advancePC,
      State.setPC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]

private def launched (base : BitVec 64) (s : State) (w : Nat) : State :=
  s.setMem (s.mem.write64 (output s) (BitVec.ofNat 64 w))
    |>.writeReg64 .x5 (wireAddress (output s) w)
    |>.setPC (base + 92)

private theorem runLaunch (base : BitVec 64) (s : State) (w fuel : Nat)
    (pc : s.pc = base + 80) (live : s.status = .Running)
    (image : HasImage base s.mem) (count : s.readReg64 .x4 = BitVec.ofNat 64 w)
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i j, i < 8 → j < 128 → output s + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    run (program base) (fuel + 3) s =
      (run (program base) fuel (launched base s w)).map
        (fun (t, trace) => (t, launchTrace base (output s) ++ trace)) := by
  let a := (s.setMem (s.mem.write64 (output s) (BitVec.ofNat 64 w))).advancePC
  let b := (a.writeReg64 .x5 (output s + 8)).advancePC
  have image' : HasImage base a.mem := preserveImage64 image apart
  have at20 := run_at ⟨20, by decide⟩ (fuel + 2) image live pc
  have at21 := run_at ⟨21, by decide⟩ (fuel + 1) image' (show a.status = .Running from live)
    (show a.pc = base + 84 by simp [a, State.advancePC, State.setMem, pc, BitVec.add_assoc])
  have at22 := run_at ⟨22, by decide⟩ fuel (show HasImage base b.mem from image') (show b.status = .Running from live)
    (show b.pc = base + 88 by simp [a, b, State.advancePC, State.setMem, State.writeReg64, pc, BitVec.add_assoc])
  simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ] at at20 at21 at22
  have e1 : (program base).evalInst (.str .X64 .x4 (.Offset .x2 0)) s = a := by
    rw [store64 _ _ writable, count]
    rfl
  have e2 : (program base).evalInst (.addSubImm .W64 .ADD .x5 .x2 8 false) a = b := by
    rw [addOffset]
    rfl
  have e3 : (program base).evalInst (.addSubShift .W64 .ADD .x5 .x5 .x4 .LSL 0) b = launched base s w := by
    rw [addWidth]
    have c : b.readReg64 .x4 = BitVec.ofNat 64 w := by
      simpa [a, b, State.setMem, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
        using count
    rw [c]
    simp [a, b, launched, wireAddress, output, State.setMem, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, pc, BitVec.ofNat_add, BitVec.add_assoc]
    funext i
    by_cases h : i = 5#5 <;> simp [h]
  rw [at20, e1, at21, e2, at22, e3]
  cases run (program base) fuel (launched base s w) <;>
    simp [a, b, launchTrace, observe, evalAddrMode, MemWidth.bytes, output, State.advancePC,
      State.setMem, State.writeReg64, pc, BitVec.add_assoc]

def postTrace (base : BitVec 64) (s : State) (w : Nat) : List Observation :=
  capacityTrace base (s.readReg64 .x1) ++
    if (available s).toNat < w then
      [.fetch (base + 120), .fetch (base + 124), .returnTo (s.readReg64 .lr)]
    else launchTrace base (output s) ++ encodeTrace base (output s) (s.readReg64 .lr) w

set_option maxHeartbeats 4000000 in
private theorem fromSelected {base : BitVec 64} {s q : State} (entry : Entry base s)
    {w : Nat} (small : w ≤ 8) (positive : 0 < w) (h : Selected base s q w (tagged (value s))) :
    ∃ t,
      run (program base) (if (available s).toNat < w then 5 else 8 + 5 * w) q =
        some (t, postTrace base s w) ∧
      if (available s).toNat < w then Returned s t 1 s.mem
      else Returned s t 0 (encodeStores (s.mem.write64 (output s) (BitVec.ofNat 64 w)) (output s)
        w (tagged (value s))) := by
  have live : q.status = .Running := h.running.trans entry.running
  have image : HasImage base q.mem := h.memory ▸ entry.image
  have aq : available q = available s := by simp [available, h.memory, h.capacityReg]
  have readable : q.mem.canRead (q.readReg64 .x1) 8 = true := by
    rw [h.memory, h.capacityReg]; exact entry.availableReadable
  let cap := (q.writeReg64 .x5 (available q)).setPState (compareFlags (available q) (BitVec.ofNat 64 w))
  have capOut : output cap = output s := by
    calc
      output cap = output q := by
        simp [cap, output, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      _ = output s := h.outputReg
  have capLink : cap.readReg64 .lr = s.readReg64 .lr := by
    calc
      cap.readReg64 .lr = q.readReg64 .lr := by
        simp [cap, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      _ = s.readReg64 .lr := h.link
  have capWidth : cap.readReg64 .x4 = BitVec.ofNat 64 w := by
    rw [← h.widthReg]
    simp [cap, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  by_cases short : (available s).toNat < w
  · let r := cap.setPC (base + 120)
    have ch := capacityCheck base q w 2 small h.pc live image h.widthReg readable
    dsimp only at ch
    have shortq : (available q).toNat < w := by rwa [aq]
    rw [if_pos shortq] at ch
    change run (program base) 5 q =
      (run (program base) 2 r).map _ at ch
    have returned := runRet base r 1 (.inr ⟨rfl, rfl⟩) live image
    refine ⟨retState r 1, ?_, ?_⟩
    · rw [if_pos short, ch, returned]
      have rl : r.readReg64 .lr = s.readReg64 .lr := capLink
      simp only [postTrace, if_pos short, retTrace, show r.pc = base + 120 by rfl, rl,
        h.capacityReg, Option.map_some, BitVec.add_assoc]
      rfl
    · simp only [if_pos short]
      have good := return_frame r 1
      refine ⟨good.result, good.memory.trans h.memory, good.pc.trans capLink,
        good.running.trans h.running, good.stack.trans h.stack, good.effects.trans h.sysTrace,
        good.vectors.trans h.vectors, ?_⟩
      intro i i0 i3 i4 i5
      rw [good.regs i i0 i3 i4 i5, ← h.regs i i3 i4 i5]
      change i ≠ 5#5 at i5
      simp [cap, r, State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write, i5]
  · let r := cap.setPC (base + 80)
    have ch := capacityCheck base q w (5 + 5 * w) small h.pc live image h.widthReg readable
    dsimp only at ch
    have shortq : ¬ (available q).toNat < w := by rwa [aq]
    rw [if_neg shortq] at ch
    change run (program base) (5 + 5 * w + 3) q =
      (run (program base) (5 + 5 * w) r).map _ at ch
    have ro : output r = output s := capOut
    have w8 : r.mem.canWrite (output r) 8 = true := by
      change q.mem.canWrite (output r) 8 = true
      rw [ro, h.memory]
      simpa [Memory.canWrite] using slice_ok s.mem (fun p => p.w && !p.x) (output s)
        (off := 0) (span := 8) entry.writable (by decide)
    have noCode : ∀ i j, i < 8 → j < 128 →
        output r + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
      rw [ro]
      exact fun i j hi hj => entry.outputCode i j (by omega) hj
    have launch := runLaunch base r w (2 + 5 * w) rfl live image capWidth w8 noCode
    let e := launched base r w
    have ei : HasImage base e.mem := preserveImage64 image noCode
    have ew : ∀ i < w, e.mem.canWrite (wireAddress (output s) i) 1 = true := by
      intro i hi
      have cell := memory64_cells r.mem (output r) (BitVec.ofNat 64 w) (wireAddress (output s) i)
        (by rw [ro]; exact fun j hj => wire_disjoint _ (by omega) hj)
      have one := slice_ok s.mem (fun p => p.w && !p.x) (output s)
        (off := 8 + i) (span := 1) entry.writable (by omega)
      change (r.mem.write64 (output r) (BitVec.ofNat 64 w)).canWrite (wireAddress (output s) i) 1 = true
      change (r.mem.write64 (output r) (BitVec.ofNat 64 w)).cells
        (output s + BitVec.ofNat 64 (8 + i)) = r.mem.cells (output s + BitVec.ofNat 64 (8+i)) at cell
      simp only [Memory.canWrite, Memory.allPerm, Bool.and_true, Memory.perm, wireAddress]
      rw [cell, show r.mem = s.mem from h.memory]
      simpa only [Memory.allPerm, Bool.and_true, Memory.perm] using one
    have ec : e.readReg64 .x5 = wireAddress (output s) w := by
      rw [← ro]
      simp [e, launched, State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have count : e.readReg64 .x4 = BitVec.ofNat 64 w := by
      rw [← capWidth]
      simp [e, launched, r, State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    obtain ⟨t, exec, done⟩ := runEncode base (output s) w e small
      (by change base + 92 = _; simp [show w ≠ 0 by omega]) live ei ec count ew
      (fun i hi j hj => entry.outputCode (8 + i) j (by omega) hj)
    have lr : e.readReg64 .lr = s.readReg64 .lr := by
      rw [← capLink]
      simp [e, launched, r, State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    refine ⟨t, ?_, ?_⟩
    · rw [if_neg short, show 8 + 5 * w = 5 + 5 * w + 3 by omega, ch,
        show 5 + 5 * w = 2 + 5 * w + 3 by omega, launch]
      change ((run (program base) (2 + 5 * w) e).map _).map _ = _
      rw [exec, lr]
      simp [postTrace, short, ro, h.capacityReg, List.append_assoc]
    · simp only [if_neg short]
      refine ⟨done.result, ?_, done.pc.trans lr, done.running.trans h.running,
        done.stack.trans h.stack, done.effects.trans h.sysTrace,
        done.vectors.trans h.vectors, ?_⟩
      · rw [done.memory]
        congr 1
        · change r.mem.write64 (output r) (BitVec.ofNat 64 w) = _
          rw [ro, show r.mem = s.mem from h.memory]
        · rw [← h.valueReg]
          simp [e, launched, cap, r, State.setPC, State.setMem, State.writeReg64, State.readReg64,
            State.setPState, RegFile.read, RegFile.write]
      · intro i i0 i3 i4 i5
        rw [done.regs i i0 i3 i4 i5, ← h.regs i i3 i4 i5]
        change i ≠ 5#5 at i5
        simp [e, launched, cap, r, State.setPC, State.setMem, State.setPState, State.writeReg64, RegFile.read, RegFile.write, i5]

private theorem encodeStores_frame (m : Memory) (base value a : BitVec 64) (n : Nat)
    (apart : ∀ i < n, a ≠ wireAddress base i) :
    (encodeStores m base n value).read8 a = m.read8 a := by
  induction n generalizing m value with
  | zero => rfl
  | succ n ih =>
    rw [encodeStores, ih _ _ (fun i hi => apart i (by omega))]
    simp [Memory.read8, Memory.write8, apart n (by omega)]

private theorem encodeStores_byte (m : Memory) (base value : BitVec 64) {n i : Nat}
    (bounded : n ≤ 8) (position : i < n) :
    (encodeStores m base n value).read8 (wireAddress base i) =
      (lowByte value (n - 1 - i)).toBitVec := by
  induction n generalizing m value with
  | zero => omega
  | succ n ih =>
    rw [encodeStores]
    by_cases h : i = n
    · subst i
      rw [encodeStores_frame _ _ _ (wireAddress base n) n (fun j hj => off_ne base (by omega) (by omega) (by omega : 8 + n ≠ 8 + j))]
      simp [lowByte, Memory.read8, Memory.write8]
    · have smaller : i < n := by omega
      rw [ih _ _ (by omega) smaller]
      rw [show n + 1 - 1 - i = n - i by omega]
      have offset : 8 * (n - i) = 8 + 8 * (n - 1 - i) := by omega
      simp only [lowByte, UInt8.toBitVec_ofBitVec, offset, BitVec.shiftRight_add]

theorem width_range (v : BitVec 64) :
    widthClass v = 1 ∨ widthClass v = 2 ∨ widthClass v = 4 ∨ widthClass v = 8 := by
  unfold widthClass
  by_cases h1 : v.toNat < 64 <;> by_cases h2 : v.toNat < 16384 <;>
    by_cases h4 : v.toNat < 1073741824 <;> simp [h1,h2,h4]

private theorem encoded_width (m : Memory) (out v : BitVec 64) {w : Nat}
    (widths : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    (encodeStores (m.write64 out (BitVec.ofNat 64 w)) out w v).read64 out = BitVec.ofNat 64 w := by
  have small : w ≤ 8 := by rcases widths with h|h|h|h <;> omega
  have atHeader (j : Nat) (hj : j < 8) :
      (encodeStores (m.write64 out (BitVec.ofNat 64 w)) out w v).read8 (out + BitVec.ofNat 64 j) =
        (m.write64 out (BitVec.ofNat 64 w)).read8 (out + BitVec.ofNat 64 j) :=
    encodeStores_frame _ _ _ _ _ (fun i hi same => wire_disjoint out (by omega) hj same.symm)
  simp only [Memory.read64]
  rw [atHeader 0 (by decide), atHeader 1 (by decide), atHeader 2 (by decide), atHeader 3 (by decide),
    atHeader 4 (by decide), atHeader 5 (by decide), atHeader 6 (by decide), atHeader 7 (by decide)]
  have ne (j k : BitVec 64) (h : j ≠ k) : out + j ≠ out + k := by
    intro eq
    apply h
    have eq := congrArg (fun x => x - out) eq
    simpa only [BitVec.add_comm out, BitVec.add_sub_cancel] using eq
  rcases widths with rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8, ne]

theorem expectedRun (base : BitVec 64) (s : State) (entry : Entry base s) :
    let w := widthClass (value s)
    ∃ t, final base s = some (t, prelude base s w ++ postTrace base s w) ∧
      if (available s).toNat < w then Returned s t 1 s.mem
      else Returned s t 0 (encodeStores (s.mem.write64 (output s) (BitVec.ofNat 64 w)) (output s)
        w (tagged (value s))) := by
  dsimp only
  have finish {w offset : Nat} (width : widthClass (value s) = w) (le : w ≤ 8) (pos : 0 < w)
      (timing : fuel s = (if (available s).toNat < w then 5 else 8 + 5 * w) + offset)
      (path : ∃ q, Selected base s q w (tagged (value s)) ∧ ∀ n,
        run (program base) (n + offset) s =
          (run (program base) n q).map (fun (t, trace) => (t, prelude base s w ++ trace))) :
      ∃ t, final base s = some (t, prelude base s w ++ postTrace base s w) ∧
        if (available s).toNat < w then Returned s t 1 s.mem
        else Returned s t 0 (encodeStores (s.mem.write64 (output s) (BitVec.ofNat 64 w)) (output s)
          w (tagged (value s))) := by
    obtain ⟨q, ready, path⟩ := path
    obtain ⟨t, ran, done⟩ := fromSelected entry le pos ready
    exact ⟨t, by rw [final, timing, path, ran]; rfl, done⟩
  by_cases a : (value s).toNat < 64
  · have w : widthClass (value s) = 1 := by simp [widthClass, a]
    rw [w]
    refine finish w (by decide) (by decide) ?_ (width1 base s entry a)
    by_cases h : (available s).toNat < 1 <;>
      simp [fuel, fits, w, h, Nat.not_le.mpr, Nat.le_of_not_gt]
  · by_cases b : (value s).toNat < 16384
    · have w : widthClass (value s) = 2 := by simp [widthClass, a, b]
      rw [w]
      refine finish w (by decide) (by decide) ?_ (width2 base s entry a b)
      by_cases h : (available s).toNat < 2 <;>
        simp [fuel, fits, w, h, Nat.not_le.mpr, Nat.le_of_not_gt]
    · by_cases c : (value s).toNat < 1073741824
      · have w : widthClass (value s) = 4 := by simp [widthClass, a, b, c]
        rw [w]
        refine finish w (by decide) (by decide) ?_ (width4 base s entry a b c)
        by_cases h : (available s).toNat < 4 <;>
          simp [fuel, fits, w, h, Nat.not_le.mpr, Nat.le_of_not_gt]
      · have w : widthClass (value s) = 8 := by simp [widthClass, a, b, c]
        rw [w]
        refine finish w (by decide) (by decide) ?_ (width8 base s entry a b c)
        by_cases h : (available s).toNat < 8 <;>
          simp [fuel, fits, w, h, Nat.not_le.mpr, Nat.le_of_not_gt]

private theorem termination : TerminationGuarantee := by
  intro base s entry
  obtain ⟨t, run, _⟩ := expectedRun base s entry
  rw [run]
  rfl

private theorem reference : ReferenceGuarantee := by
  intro base s entry t trace exec
  obtain ⟨u, run, frame⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  rw [result_cases]
  by_cases short : (available s).toNat < widthClass (value s)
  · simp only [fits, decide_eq_true_eq, Nat.not_le.mpr short, if_false, if_pos short] at frame ⊢
    exact ⟨frame.result, frame.memory⟩
  · simp only [fits, decide_eq_true_eq, Nat.le_of_not_gt short, if_true, if_neg short] at frame ⊢
    refine ⟨frame.result, ?_, ?_⟩
    · rw [frame.memory, loopBytes_length]
      exact encoded_width _ _ _ (width_range _)
    · intro i hi
      have pos : i < widthClass (value s) := by simpa only [loopBytes_length] using hi
      rw [frame.memory, loopBytes_get _ pos]
      apply encodeStores_byte
      · rcases width_range (value s) with h|h|h|h <;> omega
      · exact pos

private theorem preservesOutside : FrameGuarantee := by
  intro base s entry t trace exec a apart
  obtain ⟨u, run, frame⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  split at frame
  · rw [frame.memory]
  · rw [frame.memory, encodeStores_frame _ _ _ _ _ (fun i hi => apart (8+i) (by omega))]
    unfold Memory.read8
    rw [memory64_cells _ _ _ _ (fun j hj => apart j (by omega))]

private theorem call : CallGuarantee := by
  intro base s entry t trace exec
  obtain ⟨u, run, frame⟩ := expectedRun base s entry
  rw [exec] at run
  have same : t = u := congrArg Prod.fst (Option.some.inj run)
  subst u
  split at frame <;> exact ⟨frame.pc, frame.stack, frame.running.trans entry.running, frame.effects, frame.regs⟩

/-- State not read by the encoder is still live in the calling writer.
    A memory predicate stable under byte stores holds after the complete run. -/
theorem callerFrame {base : BitVec 64} {s t : State} {trace}
    (entry : Entry base s) (exec : final base s = some (t, trace)) :
    t.vregs = s.vregs ∧ ∀ P : Memory → Prop, P s.mem →
      (∀ m a v, P m → P (m.write8 a v)) → P t.mem := by
  obtain ⟨u, run, frame⟩ := expectedRun base s entry
  rw [exec] at run
  cases run
  split at frame
  · exact ⟨frame.vectors, fun _ h _ => frame.memory.symm ▸ h⟩
  refine ⟨frame.vectors, ?_⟩
  intro P initial step
  have loop (out : BitVec 64) (n : Nat) (m : Memory) (v : BitVec 64) (h : P m) :
      P (encodeStores m out n v) := by
    induction n generalizing m v with
    | zero => exact h
    | succ n ih => exact ih _ _ (step _ _ _ h)
  rw [frame.memory]
  apply loop
  simp only [Memory.write64]
  repeat apply step
  exact initial

private theorem publicTrace : PublicTrace := by
  rintro base _ s u entry_s entry_u ⟨rfl, input, cap, out, target, width, available⟩
  obtain ⟨t, run, _⟩ := expectedRun base s entry_s
  obtain ⟨v, ran, _⟩ := expectedRun base u entry_u
  rw [run, ran]
  simp [prelude, postTrace, input, cap, out, target, width, available]

theorem equal : EqualExpected := by
  exact ⟨reference, termination, reference, reference, reference, reference, preservesOutside,
    preservesOutside, preservesOutside, preservesOutside, preservesOutside, preservesOutside,
    preservesOutside, call, call, preservesOutside, call, termination, termination,
    publicTrace, publicTrace, publicTrace, publicTrace, reference, publicTrace,
    call, reference, preservesOutside, call⟩

#print axioms equal

end Quic.Vput.ARM64
