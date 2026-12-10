import Requirements.QuicVput2ARM64
import Proofs.QuicVput2Reference

namespace Quic.Vput2.ARM64
open Arm64

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

theorem shift8 (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 8 63) s =
      (s.writeReg64 .x3 (s.readReg64 .x2 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg64]
theorem load_input (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .W64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    readable]

theorem selector (base : BitVec 64) (s : State) :
    (program base).evalInst (.logicalImm .W32 .ORR .x3 .x3 0x0000004000000040) s =
      (s.writeReg32 .x3 (s.readReg32 .x3 ||| 64#32)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, State.writeReg32]

theorem store_byte (base : BitVec 64) (s : State) (reg : Reg) (off : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 .x1 + off) 1 = true) :
    (program base).evalInst (.str .B8 reg (.Offset .x1 off)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x1 + off) ((s.readReg64 reg).truncate 8))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, MemWidth.bytes, Memory.writeSized, writable]

theorem success (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl


@[simp] theorem canWrite_write8 (m : Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite q n = m.canWrite q n := by
  have perm (a : BitVec 64) : (m.write8 p b).perm a = m.perm a := by
    by_cases eq : a = p
    · subst a
      simp only [Memory.perm, Memory.write8, Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    unfold Memory.canWrite at ih ⊢
    simp only [Memory.allPerm, perm, ih]

theorem doReturn (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by rfl


theorem whole_call (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true) :
    let v := s.mem.read64 (s.readReg64 .x0)
    let out := s.readReg64 .x1
    let final := execute base s
    final.mem = (s.mem.write8 out (((v >>> 8).truncate 8) ||| 64#8)).write8 (out + 1) (v.truncate 8) ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → final.regs.read i = s.regs.read i) := by
  simp only [execute, instructions, List.foldl_cons, List.foldl_nil]
  rw [load_input _ _ readable, shift8, selector, store_byte _ _ .x3 0,
    store_byte _ _ .x2 1, success, doReturn]
  all_goals simp_all [State.readReg64, State.writeReg64, State.readReg32,
    State.writeReg32, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_words
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl


theorem stepAt {base : BitVec 64} {s : State} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (address : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [address]
  exact fetch_instruction loaded i

/-- A store outside the instruction image leaves it executable and unchanged. -/
theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 28 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 7 := i.isLt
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
      have step := stepAt i entry.1 entry.2.1 entry.2.2
      apply Steps.snoc (ih (by omega))
      simpa [prefixState, i, getElem!_pos, show n < instructions.length by change n < 7; omega] using step
  exact prefixes 7 (by omega)

theorem prefix_complete (base : BitVec 64) (s : State) :
    prefixState base s 7 = execute base s := by rfl


theorem prefix_one (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    prefixState base s 1 = (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  exact load_input base s readable

theorem prefix_two (base : BitVec 64) (s : State) :
    prefixState base s 2 =
      ((prefixState base s 1).writeReg64 .x3 ((prefixState base s 1).readReg64 .x2 >>> 8)).advancePC := by
  exact shift8 base _

theorem prefix_three (base : BitVec 64) (s : State) :
    prefixState base s 3 =
      ((prefixState base s 2).writeReg32 .x3 ((prefixState base s 2).readReg32 .x3 ||| 64#32)).advancePC := by
  exact selector base _

theorem prefix_four (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true) :
    prefixState base s 4 =
      ((prefixState base s 3).setMem ((prefixState base s 3).mem.write8
        ((prefixState base s 3).readReg64 .x1)
        (((prefixState base s 3).readReg64 .x3).truncate 8))).advancePC := by
  have writable : (prefixState base s 3).mem.canWrite ((prefixState base s 3).readReg64 .x1) 1 = true := by
    rw [prefix_three, prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.writeReg32, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write] using w0
  simpa using store_byte base (prefixState base s 3) .x3 0 (by simpa using writable)

theorem prefix_five (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true) :
    prefixState base s 5 =
      ((prefixState base s 4).setMem ((prefixState base s 4).mem.write8
        ((prefixState base s 4).readReg64 .x1 + 1)
        (((prefixState base s 4).readReg64 .x2).truncate 8))).advancePC := by
  have writable : (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true := by
    rw [prefix_four base s readable w0, prefix_three, prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.readReg32, State.writeReg32, State.writeReg64, State.advancePC, State.setPC,
      State.setMem, RegFile.read, RegFile.write] using w1
  exact store_byte base _ .x2 1 writable

theorem prefix_six (base : BitVec 64) (s : State) :
    prefixState base s 6 = ((prefixState base s 5).writeReg64 .x0 0).advancePC := by
  exact success base _

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem ready_from_entry (base : BitVec 64) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (entryPC : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (apart0 : ∀ j, j < 28 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 28 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j) :
    ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have image0 (a : BitVec 8) : HasImage base (s.mem.write8 (s.readReg64 .x1) a) :=
    preserveImage image apart0 a
  have image1 (a b : BitVec 8) : HasImage base
      ((s.mem.write8 (s.readReg64 .x1) a).write8 (s.readReg64 .x1 + 1) b) :=
    preserveImage (image0 a) apart1 b
  change ∀ a, HasImage base (s.mem.write8 (s.regs.regs 1#5) a) at image0
  change ∀ a b, HasImage base ((s.mem.write8 (s.regs.regs 1#5) a).write8 (s.regs.regs 1#5 + 1) b) at image1
  intro i
  have h : i.val < 7 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> simp only [h]
  all_goals try simp only [prefix_six, prefix_five base s readable w0 w1,
    prefix_four base s readable w0, prefix_three, prefix_two, prefix_one base s readable]
  all_goals simp [prefixState, State.readReg64, State.readReg32, State.writeReg32,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    image0, image1, image, running, entryPC, BitVec.add_assoc]
  all_goals first | apply image0 | apply image1

theorem entry_grants (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    s.mem.canRead (s.readReg64 .x0) 8 = true ∧
    s.mem.canWrite (s.readReg64 .x1) 1 = true ∧
    s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true := by
  have r := entry.readable
  have w := entry.writable
  simp [Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree] at r w ⊢
  simp_all [BitVec.add_assoc]

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem entry_replay (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    Steps (program base) 7 s (execute base s) := by
  obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
  have apart0 : ∀ j, j < 28 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j := by
    intro j h
    simpa using entry.outputCodeDisjoint 0 j (by decide) h
  have apart1 : ∀ j, j < 28 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j := by
    intro j h
    simpa using entry.outputCodeDisjoint 1 j (by decide) h
  have ready := ready_from_entry base s entry.image entry.running entry.entryPC readable w0 w1 apart0 apart1
  simpa [prefix_complete] using replay_ready base s ready

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem expectedState_eq (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    execute base s = expectedState s := by
  obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
  rw [← prefix_complete]
  change (program base).evalInst (.ret .lr) (prefixState base s 6) = _
  rw [doReturn, prefix_six, prefix_five base s readable w0 w1,
    prefix_four base s readable w0, prefix_three, prefix_two, prefix_one base s readable]
  simp [expectedState, State.readReg64, State.writeReg32, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, State.readReg32, RegFile.read, RegFile.write]
  funext i
  split <;> simp_all

theorem whole_call_frame (base : BitVec 64) (s : State) (address : BitVec 64)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (d0 : address ≠ s.readReg64 .x1) (d1 : address ≠ s.readReg64 .x1 + 1) :
    (execute base s).mem.read8 address = s.mem.read8 address := by
  rw [(whole_call base s readable w0 w1).1]
  simp_all [Memory.read8, Memory.write8]

theorem entry_reference (base : BitVec 64) (s : State) (value : UInt64)
    (bound : value.toNat < 16384) (entry : ScopedEntry base s)
    (input : s.mem.read64 (s.readReg64 .x0) = value.toBitVec) :
    resultBytes (execute base s) (s.readReg64 .x1) = encode value bound := by
  obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
  have memory := (whole_call base s readable w0 w1).1
  have bits := reference_bits value bound
  apply (List.map_inj_right (fun _ _ h => UInt8.toBitVec_inj.mp h)).mp
  rw [resultBytes, memory, bits]
  simp [Memory.write8, Memory.read8, input,
    UInt8.toBitVec_ofNat', ← BitVec.ofNat_toNat 8 (value.toBitVec >>> 8),
    ← BitVec.ofNat_toNat 8 value.toBitVec, BitVec.toNat_ushiftRight]
  repeat' first | constructor | (apply BitVec.eq_of_toNat_eq <;> simp)

end Quic.Vput2.ARM64
