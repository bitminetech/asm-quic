import Models.QuicPut16ARM64
import Requirements.QuicPut16ARM64
import Std.Tactic.BVDecide

namespace Quic.Put16.ARM64

open Arm64

/-- Shifting the loaded word by one byte selects the second input byte. -/
theorem read32_second (m : Memory) (p : BitVec 64) :
    ((m.read32 p >>> 8).truncate 8) = m.read8 (p + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [Memory.read32, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.add_zero]
  intro bound
  simp [bound]

theorem reference_input (m : Memory) (p : BitVec 64) :
    (Quic.Put16.reference (UInt64.ofNat (m.read64 p).toNat)).toList =
      [UInt8.ofNat (m.read8 (p + 1)).toNat, UInt8.ofNat (m.read8 p).toNat] := by
  rw [Quic.Put16.reference_bytes]
  simp only [List.cons.injEq, and_true]
  constructor <;> apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
  all_goals simp only [UInt8.toBitVec_ofNat', BitVec.getLsbD_ofNat]
  all_goals simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (m.read64 p).isLt]
  all_goals intro bound
  · change (decide (i < 8) && ((m.read64 p).toNat / 256).testBit i) = _
    rw [show 256 = 2 ^ 8 by decide, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    simp only [Memory.read64, BitVec.add_zero, BitVec.testBit_toNat]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ i + 8 < 8 by omega, Nat.add_sub_cancel]
    rw [BitVec.getLsbD_append]
    simp [bound]
  · change (decide (i < 8) && (m.read64 p).toNat.testBit i) = _
    rw [BitVec.testBit_toNat]
    simp only [Memory.read64, BitVec.add_zero, BitVec.testBit_toNat]
    rw [BitVec.getLsbD_append]
    simp [bound]

/-- The full caller grants imply the individual instruction grants. -/
theorem entry_grants (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    s.mem.canRead (s.readReg64 .x0) 4 = true ∧
    s.mem.canRead (s.readReg64 .x0) 1 = true ∧
    s.mem.canWrite (s.readReg64 .x1) 1 = true ∧
    s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true := by
  have r := entry.readable
  have w := entry.writable
  simp [Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree] at r w ⊢
  simp_all

/-- The recorded words decode to the intended instruction sequence. -/
theorem words_decode : words.map decode = instructions.map some := by
  decide +kernel

/-- Each loaded word fetches as the decoded instruction at that site. -/
theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) words_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

/-- A loaded, running machine at a recorded site takes the corresponding ISA step. -/
theorem step_instruction {base : BitVec 64} {s : State} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (address : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [address]
  exact fetch_instruction loaded i

/-- The modeled bitfield instruction shifts the low word right by one byte. -/
theorem eval_shift (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x2 .x2 8 31) s =
      (s.writeReg32 .x2 (s.readReg32 .x2 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg,
    State.writeReg, State.writeReg32]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  intro bound
  by_cases small : i < 32
  · simp [bound, small]
  · have beyond : 32 ≤ 8 + i := by omega
    simp [small, BitVec.getLsbD_of_ge (s.readReg32 .x2) (8 + i) beyond]

/-- The first instruction reads the low four bytes of the input. -/
theorem eval_load32 (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x2 (.Offset .x0 0)) s =
      (s.writeReg32 .x2 (s.mem.read32 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.writeReg32, readable]

/-- The second load reads the least significant byte of the input. -/
theorem eval_load8 (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false .x2 (.Offset .x0 0)) s =
      (s.writeReg32 .x2 ((s.mem.read8 (s.readReg64 .x0)).zeroExtend 32)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.writeReg32, readable]

/-- Each modeled store writes a single byte at the selected output offset. -/
theorem eval_store (base : BitVec 64) (s : State) (offset : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 .x1 + offset) 1 = true) :
    (program base).evalInst (.str .B8 .x2 (.Offset .x1 offset)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x1 + offset)
        ((s.readReg64 .x2).truncate 8))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, writable]

/-- The modeled status-setting instruction clears the return register. -/
theorem eval_status (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl

/-- The modeled return branches to the caller's link register. -/
theorem eval_return (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

private theorem perm_write8 (m : Memory) (p q : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm q = m.perm q := by
  by_cases eq : q = p
  · subst q
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem canRead_write8_other (m : Memory) (p q : BitVec 64) (b : BitVec 8)
    (different : q ≠ p) : (m.write8 p b).canRead q 1 = m.canRead q 1 := by
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.isLazyFree,
    Memory.write8, Memory.perm, different]

@[simp] theorem canWrite_write8 (m : Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite q n = m.canWrite q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    unfold Memory.canWrite at ih ⊢
    simp only [Memory.allPerm, perm_write8, ih]

theorem read8_write8_other (m : Memory) (p q : BitVec 64) (b : BitVec 8) (different : q ≠ p) :
    (m.write8 p b).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, different]

/-- An output store outside the instruction image preserves that image. -/
theorem preserve_image {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 28 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have apart' (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 7 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, apart' j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have execSame : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have wordSame : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, execSame.trans executable, wordSame.trans word⟩

/-- Both output stores preserve the code image under the caller's separation. -/
theorem entry_preserves_image (base : BitVec 64) (s : State) (entry : ScopedEntry base s)
    (first second : BitVec 8) :
    HasImage base ((s.mem.write8 (s.readReg64 .x1) first).write8
      (s.readReg64 .x1 + 1) second) := by
  have apart0 : ∀ j, j < 28 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j := by
    intro j bound
    simpa using entry.outputCodeDisjoint 0 j (by decide) bound
  have apart1 : ∀ j, j < 28 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j := by
    intro j bound
    simpa using entry.outputCodeDisjoint 1 j (by decide) bound
  exact preserve_image (preserve_image entry.image apart0 first) apart1 second

theorem prefix_one (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    prefixState base s 1 =
      (s.writeReg32 .x2 (s.mem.read32 (s.readReg64 .x0))).advancePC := by
  change (program base).evalInst (.ldr .W32 .W32 false .x2 (.Offset .x0 0)) s = _
  exact eval_load32 base s (entry_grants base s entry).1

theorem prefix_two (base : BitVec 64) (s : State) :
    prefixState base s 2 =
      ((prefixState base s 1).writeReg32 .x2 ((prefixState base s 1).readReg32 .x2 >>> 8)).advancePC := by
  change (program base).evalInst (.bitfield .W32 .UBFM .x2 .x2 8 31) (prefixState base s 1) = _
  exact eval_shift base _

theorem prefix_two_writable (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true := by
  rw [prefix_two, prefix_one base s entry]
  simpa [State.readReg64, State.writeReg32, State.advancePC, State.setPC, RegFile.read, RegFile.write]
    using (entry_grants base s entry).2.2.1

theorem prefix_three (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    prefixState base s 3 =
      ((prefixState base s 2).setMem ((prefixState base s 2).mem.write8
        ((prefixState base s 2).readReg64 .x1)
        (((prefixState base s 2).readReg64 .x2).truncate 8))).advancePC := by
  change (program base).evalInst (.str .B8 .x2 (.Offset .x1 0)) (prefixState base s 2) = _
  simpa using eval_store base (prefixState base s 2) 0 (by simpa using prefix_two_writable base s entry)

theorem prefix_three_readable (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (prefixState base s 3).mem.canRead ((prefixState base s 3).readReg64 .x0) 1 = true := by
  have separate : s.readReg64 .x0 ≠ s.readReg64 .x1 := by
    simpa using entry.inputOutputDisjoint 0 0 (by decide) (by decide)
  rw [prefix_three base s entry, prefix_two, prefix_one base s entry]
  change (s.mem.write8 (s.readReg64 .x1) _).canRead (s.readReg64 .x0) 1 = true
  rw [canRead_write8_other _ _ _ _ separate]
  exact (entry_grants base s entry).2.1

theorem prefix_four (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    prefixState base s 4 =
      ((prefixState base s 3).writeReg32 .x2
        (((prefixState base s 3).mem.read8 ((prefixState base s 3).readReg64 .x0)).zeroExtend 32)).advancePC := by
  change (program base).evalInst (.ldr .W32 .B8 false .x2 (.Offset .x0 0)) (prefixState base s 3) = _
  exact eval_load8 base _ (prefix_three_readable base s entry)

theorem prefix_four_writable (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true := by
  rw [prefix_four base s entry, prefix_three base s entry, prefix_two, prefix_one base s entry]
  change (s.mem.write8 (s.readReg64 .x1) _).canWrite (s.readReg64 .x1 + 1) 1 = true
  rw [canWrite_write8]
  exact (entry_grants base s entry).2.2.2

theorem prefix_five (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    prefixState base s 5 =
      ((prefixState base s 4).setMem ((prefixState base s 4).mem.write8
        ((prefixState base s 4).readReg64 .x1 + 1)
        (((prefixState base s 4).readReg64 .x2).truncate 8))).advancePC := by
  change (program base).evalInst (.str .B8 .x2 (.Offset .x1 1)) (prefixState base s 4) = _
  exact eval_store base _ 1 (prefix_four_writable base s entry)

theorem prefix_six (base : BitVec 64) (s : State) :
    prefixState base s 6 = ((prefixState base s 5).writeReg64 .x0 0).advancePC := by
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (prefixState base s 5) = _
  exact eval_status base _

theorem prefix_complete (base : BitVec 64) (s : State) :
    prefixState base s 7 = execute base s := by
  rfl

/-- Conditional replay of the seven sites. Establishing the premises from
entry and code/output separation is a separate proof obligation. -/
theorem replay_ready (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Steps (program base) 7 s (prefixState base s 7) := by
  have prefixes (n : Nat) (bound : n ≤ 7) : Steps (program base) n s (prefixState base s n) := by
    induction n with
    | zero => exact .zero s
    | succ n ih =>
      let i : Fin words.length := ⟨n, by change n < 7; omega⟩
      have entry := ready i
      have step := step_instruction i entry.1 entry.2.1 entry.2.2
      apply Steps.snoc (ih (by omega))
      simpa [prefixState, i, getElem!_pos, show n < instructions.length by change n < 7; omega] using step
  exact prefixes 7 (by omega)

/-- The straight-line instruction evaluation writes the two low input bytes. -/
theorem whole_call (base : BitVec 64) (s : State)
    (readable4 : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (readable1 : s.mem.canRead (s.readReg64 .x0) 1 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (separate : s.readReg64 .x0 ≠ s.readReg64 .x1) :
    let v := s.mem.read32 (s.readReg64 .x0)
    let out := s.readReg64 .x1
    let final := execute base s
    final.mem = (s.mem.write8 out ((v >>> 8).truncate 8)).write8 (out + 1)
      (s.mem.read8 (s.readReg64 .x0)) ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → final.regs.read i = s.regs.read i) := by
  have sh8 (v : BitVec 32) : (v.zeroExtend 64 >>> 8).truncate 8 = (v >>> 8).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    intro bound
    have within : 8 + i < 64 := by omega
    simp [bound, within]
  simp only [execute, instructions, List.foldl_cons, List.foldl_nil]
  rw [eval_load32 _ _ readable4, eval_shift, eval_store _ _ 0, eval_load8,
    eval_store _ _ 1, eval_status, eval_return]
  all_goals simp_all [State.readReg64, State.writeReg64, State.readReg32,
    State.writeReg32, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    read8_write8_other, canRead_write8_other]

/-- The scoped caller grants imply the straight-line evaluation result. -/
theorem entry_evaluation (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    let v := s.mem.read32 (s.readReg64 .x0)
    let out := s.readReg64 .x1
    let final := execute base s
    final.mem = (s.mem.write8 out ((v >>> 8).truncate 8)).write8 (out + 1)
      (s.mem.read8 (s.readReg64 .x0)) ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → final.regs.read i = s.regs.read i) := by
  obtain ⟨r4, r1, w0, w1⟩ := entry_grants base s entry
  have separate : s.readReg64 .x0 ≠ s.readReg64 .x1 := by
    simpa using entry.inputOutputDisjoint 0 0 (by decide) (by decide)
  exact whole_call base s r4 r1 w0 w1 separate

/-- The straight-line execution writes the EthLib reference bytes. -/
theorem entry_reference (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    resultBytes (execute base s) (s.readReg64 .x1) =
      (Quic.Put16.reference (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)).toList := by
  have result := entry_evaluation base s entry
  have distinct : s.readReg64 .x1 ≠ s.readReg64 .x1 + 1 := by
    intro equal
    have impossible := congrArg (fun x : BitVec 64 => x - s.readReg64 .x1) equal
    dsimp only at impossible
    rw [BitVec.add_comm (s.readReg64 .x1) 1, BitVec.add_sub_cancel] at impossible
    simp at impossible
  rw [resultBytes, result.1, read32_second, reference_input]
  simp [Memory.read8, Memory.write8]

/-- The straight-line execution preserves every other memory byte. -/
theorem entry_memory_frame (base : BitVec 64) (s : State) (entry : ScopedEntry base s)
    (a : BitVec 64) (outside0 : a ≠ s.readReg64 .x1)
    (outside1 : a ≠ s.readReg64 .x1 + 1) :
    (execute base s).mem.read8 a = s.mem.read8 a := by
  have result := entry_evaluation base s entry
  rw [result.1]
  rw [read8_write8_other _ _ _ _ outside1, read8_write8_other _ _ _ _ outside0]

/-- The scoped value and frame result follows once the replay premises hold.
Deriving those premises from entry is a separate outstanding obligation. -/
theorem scoped_of_ready (base : BitVec 64) (s : State) (entry : ScopedEntry base s)
    (ready : ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    ∃ final, Steps (program base) 7 s final ∧
      resultBytes final (s.readReg64 .x1) =
        (Quic.Put16.reference (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)).toList ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = .Running ∧
      (∀ a, a ≠ s.readReg64 .x1 → a ≠ s.readReg64 .x1 + 1 →
        final.mem.read8 a = s.mem.read8 a) ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → final.regs.read i = s.regs.read i) := by
  refine ⟨execute base s, ?_, entry_reference base s entry, ?_⟩
  · simpa [prefix_complete] using replay_ready base s ready
  · obtain ⟨_, status, pc, sp, state, regs⟩ := entry_evaluation base s entry
    exact ⟨status, pc, sp, state.trans entry.running,
      fun a h0 h1 => entry_memory_frame base s entry a h0 h1, regs⟩

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem ready_from_entry (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have apart0 : ∀ j, j < 28 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j := by
    intro j bound
    simpa using entry.outputCodeDisjoint 0 j (by decide) bound
  have image0 (b : BitVec 8) : HasImage base (s.mem.write8 (s.readReg64 .x1) b) :=
    preserve_image entry.image apart0 b
  have image1 (a b : BitVec 8) : HasImage base ((s.mem.write8 (s.readReg64 .x1) a).write8 (s.readReg64 .x1 + 1) b) :=
    entry_preserves_image base s entry a b
  change ∀ b, HasImage base (s.mem.write8 (s.regs.regs 1#5) b) at image0
  change ∀ a b, HasImage base ((s.mem.write8 (s.regs.regs 1#5) a).write8 (s.regs.regs 1#5 + 1) b) at image1
  intro i
  have h : i.val < 7 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> simp only [h]
  all_goals try simp only [prefix_six, prefix_five base s entry, prefix_four base s entry,
    prefix_three base s entry, prefix_two, prefix_one base s entry]
  all_goals simp [prefixState, State.readReg64, State.writeReg32, State.writeReg64, State.advancePC, State.setPC,
    State.setMem, RegFile.read, RegFile.write, image0, image1, entry.image, entry.running, entry.entryPC,
    BitVec.add_assoc]
  all_goals first | apply image0 | apply image1

/-- Scoped execution follows from the entry conditions, without replay assumptions. -/
theorem scoped_expected : ScopedExpected := by
  intro base s entry
  exact scoped_of_ready base s entry (ready_from_entry base s entry)

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- Every modeled component outside the specified register, memory, and PC changes is unchanged. -/
theorem expectedState_eq (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    execute base s = expectedState s := by
  have distinct : s.readReg64 .x0 ≠ s.readReg64 .x1 := by
    simpa using entry.inputOutputDisjoint 0 0 (by decide) (by decide)
  have sh8 (v : BitVec 32) : (v.zeroExtend 64 >>> 8).truncate 8 = (v >>> 8).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    intro bound
    have within : 8 + i < 64 := by omega
    simp [bound, within]
  simp [State.readReg64, RegFile.read] at distinct
  rw [← prefix_complete]
  change (program base).evalInst (.ret .lr) (prefixState base s 6) = _
  rw [eval_return, prefix_six, prefix_five base s entry, prefix_four base s entry,
    prefix_three base s entry, prefix_two, prefix_one base s entry]
  simp [expectedState, State.readReg64, State.writeReg32, State.writeReg64, State.advancePC,
    State.setPC, State.setMem, State.readReg32, RegFile.read, RegFile.write, read8_write8_other, distinct, sh8]
  funext i
  split <;> simp_all

end Quic.Put16.ARM64
