import Requirements.QuicPut24ARM64Contract
import Std.Tactic.BVDecide
import Proofs.QuicPut24Reference

namespace Quic.Put24.ARM64
open Arm64

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

theorem shift16 (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x3 .x2 16 31) s =
      (s.writeReg32 .x3 (s.readReg32 .x2 >>> 16)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg32]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  intro bound
  by_cases small : i < 32
  · simp [bound, small]
  · have beyond : 32 ≤ 16 + i := by omega
    simp [small, BitVec.getLsbD_of_ge (s.readReg32 .x2) (16 + i) beyond]

theorem shift8 (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x3 .x2 8 31) s =
      (s.writeReg32 .x3 (s.readReg32 .x2 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg32]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  intro bound
  by_cases small : i < 32
  · simp [bound, small]
  · have beyond : 32 ≤ 8 + i := by omega
    simp [small, BitVec.getLsbD_of_ge (s.readReg32 .x2) (8 + i) beyond]


theorem load_input (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x2 (.Offset .x0 0)) s =
      (s.writeReg32 .x2 (s.mem.read32 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg32,
    readable]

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

/-- Every architectural step uses the stated addresses and success value. -/
theorem whole_call (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true) :
    let v := s.mem.read32 (s.readReg64 .x0)
    let out := s.readReg64 .x1
    let final := execute base s
    final.mem = ((s.mem.write8 out ((v >>> 16).truncate 8)).write8 (out + 1) ((v >>> 8).truncate 8)).write8 (out + 2) (v.truncate 8) ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → final.regs.read i = s.regs.read i) := by
  have sh16 (v : BitVec 32) : (v.zeroExtend 64 >>> 16).truncate 8 = (v >>> 16).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  have sh8 (v : BitVec 32) : (v.zeroExtend 64 >>> 8).truncate 8 = (v >>> 8).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  simp only [execute, instructions, List.foldl_cons, List.foldl_nil]
  rw [load_input _ _ readable, shift16, store_byte _ _ .x3 0, shift8,
    store_byte _ _ .x3 1, store_byte _ _ .x2 2, success, doReturn]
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
    (apart : ∀ j, j < 32 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 8 := i.isLt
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

/-- Direct instruction execution writes the EthLib bytes when the input word
    represents the supplied portable value. This is not yet a fetch/retire proof. -/
theorem whole_call_reference (base : BitVec 64) (s : State) (value : UInt64)
    (input : s.mem.read32 (s.readReg64 .x0) = value.toBitVec.truncate 32)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true) :
    (execute base s).mem = s.mem.writeBytes (s.readReg64 .x1) ((encode value).map UInt8.toBitVec) := by
  have effect := (whole_call base s readable w0 w1 w2).1
  rw [reference_low32, ← input]
  simpa [Memory.writeBytes, BitVec.add_assoc] using effect



theorem read64_low32 (memory : Memory) (address : BitVec 64) :
    (memory.read64 address).truncate 32 = memory.read32 address := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [Memory.read64, Memory.read32, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  intro h
  simp only [h, decide_true, Bool.true_and]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i - 8 < 8
    · simp [h1, h2]
    · by_cases h3 : i - 8 - 8 < 8
      · simp [h1, h2, h3]
      · have h4 : i - 8 - 8 - 8 < 8 := by omega
        simp [h1, h2, h3, h4]

/-- An eight-byte little-endian input establishes the low-word premise. -/
theorem whole_call_reference_u64 (base : BitVec 64) (s : State) (value : UInt64)
    (input : s.mem.read64 (s.readReg64 .x0) = value.toBitVec)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true) :
    (execute base s).mem = s.mem.writeBytes (s.readReg64 .x1) ((encode value).map UInt8.toBitVec) := by
  apply whole_call_reference base s value _ readable w0 w1 w2
  rw [← input, read64_low32]

/-- Every byte outside the declared output is unchanged by the modeled call. -/
theorem whole_call_frame (base : BitVec 64) (s : State) (address : BitVec 64)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true)
    (d0 : address ≠ s.readReg64 .x1)
    (d1 : address ≠ s.readReg64 .x1 + 1)
    (d2 : address ≠ s.readReg64 .x1 + 2) :
    (execute base s).mem.read8 address = s.mem.read8 address := by
  rw [(whole_call base s readable w0 w1 w2).1]
  simp_all [Memory.read8, Memory.write8]

/-- Conditional fetched replay. The per-prefix image, running status and PC
    premises still need to be derived from the caller entry conditions. -/
theorem replay_ready (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Steps (program base) 8 s (prefixState base s 8) := by
  have prefixes (n : Nat) (bound : n ≤ 8) : Steps (program base) n s (prefixState base s n) := by
    induction n with
    | zero => exact .zero s
    | succ n ih =>
      let i : Fin words.length := ⟨n, by change n < 8; omega⟩
      have entry := ready i
      have step := stepAt i entry.1 entry.2.1 entry.2.2
      apply Steps.snoc (ih (by omega))
      simpa [prefixState, i, getElem!_pos, show n < instructions.length by change n < 8; omega] using step
  exact prefixes 8 (by omega)

theorem prefix_complete (base : BitVec 64) (s : State) :
    prefixState base s 8 = execute base s := by rfl

/-- Fetched replay and observable effects under explicit prefix readiness. -/
theorem fetched_call_of_ready (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val))
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true) :
    Steps (program base) 8 s (execute base s) ∧
    (execute base s).readReg64 .x0 = 0 ∧
    (execute base s).pc = s.readReg64 .lr ∧
    (execute base s).sp = s.sp ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 →
      (execute base s).regs.read i = s.regs.read i) := by
  have replay := replay_ready base s ready
  rw [prefix_complete] at replay
  have result := whole_call base s readable w0 w1 w2
  exact ⟨replay, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.2⟩

theorem prefix_one (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    prefixState base s 1 = (s.writeReg32 .x2 (s.mem.read32 (s.readReg64 .x0))).advancePC := by
  exact load_input base s readable

theorem prefix_two (base : BitVec 64) (s : State) :
    prefixState base s 2 =
      ((prefixState base s 1).writeReg32 .x3 ((prefixState base s 1).readReg32 .x2 >>> 16)).advancePC := by
  exact shift16 base _

theorem prefix_three (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true) :
    prefixState base s 3 =
      ((prefixState base s 2).setMem ((prefixState base s 2).mem.write8
        ((prefixState base s 2).readReg64 .x1)
        (((prefixState base s 2).readReg64 .x3).truncate 8))).advancePC := by
  have writable : (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true := by
    rw [prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.writeReg32, State.advancePC, State.setPC, RegFile.read, RegFile.write] using w0
  simpa using store_byte base (prefixState base s 2) .x3 0 (by simpa using writable)

theorem prefix_four (base : BitVec 64) (s : State) :
    prefixState base s 4 =
      ((prefixState base s 3).writeReg32 .x3 ((prefixState base s 3).readReg32 .x2 >>> 8)).advancePC := by
  exact shift8 base _

theorem prefix_five (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true) :
    prefixState base s 5 =
      ((prefixState base s 4).setMem ((prefixState base s 4).mem.write8
        ((prefixState base s 4).readReg64 .x1 + 1)
        (((prefixState base s 4).readReg64 .x3).truncate 8))).advancePC := by
  have writable : (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true := by
    rw [prefix_four, prefix_three base s readable w0, prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.readReg32, State.writeReg32, State.writeReg64, State.advancePC, State.setPC,
      State.setMem, RegFile.read, RegFile.write] using w1
  exact store_byte base _ .x3 1 writable

theorem prefix_six (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true) :
    prefixState base s 6 =
      ((prefixState base s 5).setMem ((prefixState base s 5).mem.write8
        ((prefixState base s 5).readReg64 .x1 + 2)
        (((prefixState base s 5).readReg64 .x2).truncate 8))).advancePC := by
  have writable : (prefixState base s 5).mem.canWrite ((prefixState base s 5).readReg64 .x1 + 2) 1 = true := by
    rw [prefix_five base s readable w0 w1, prefix_four, prefix_three base s readable w0,
      prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.readReg32, State.writeReg32, State.writeReg64, State.advancePC, State.setPC,
      State.setMem, RegFile.read, RegFile.write] using w2
  exact store_byte base _ .x2 2 writable

theorem prefix_seven (base : BitVec 64) (s : State) :
    prefixState base s 7 = ((prefixState base s 6).writeReg64 .x0 0).advancePC := by
  exact success base _

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
/-- Initial executable code, access permissions and code/output separation
    establish readiness at each of the eight fetched sites. -/
theorem ready_from_entry (base : BitVec 64) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (entryPC : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true)
    (apart0 : ∀ j, j < 32 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 32 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ j, j < 32 → s.readReg64 .x1 + 2 ≠ base + BitVec.ofNat 64 j) :
    ∀ i : Fin words.length,
      HasImage base (prefixState base s i.val).mem ∧
      (prefixState base s i.val).status = .Running ∧
      (prefixState base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have image0 (a : BitVec 8) : HasImage base (s.mem.write8 (s.readReg64 .x1) a) :=
    preserveImage image apart0 a
  have image1 (a b : BitVec 8) : HasImage base
      ((s.mem.write8 (s.readReg64 .x1) a).write8 (s.readReg64 .x1 + 1) b) :=
    preserveImage (image0 a) apart1 b
  have image2 (a b c : BitVec 8) : HasImage base
      (((s.mem.write8 (s.readReg64 .x1) a).write8 (s.readReg64 .x1 + 1) b).write8
        (s.readReg64 .x1 + 2) c) := preserveImage (image1 a b) apart2 c
  change ∀ a, HasImage base (s.mem.write8 (s.regs.regs 1#5) a) at image0
  change ∀ a b, HasImage base ((s.mem.write8 (s.regs.regs 1#5) a).write8 (s.regs.regs 1#5 + 1) b) at image1
  change ∀ a b c, HasImage base (((s.mem.write8 (s.regs.regs 1#5) a).write8 (s.regs.regs 1#5 + 1) b).write8 (s.regs.regs 1#5 + 2) c) at image2
  intro i
  have h : i.val < 8 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> simp only [h]
  all_goals try simp only [prefix_seven, prefix_six base s readable w0 w1 w2,
    prefix_five base s readable w0 w1, prefix_four, prefix_three base s readable w0,
    prefix_two, prefix_one base s readable]
  all_goals simp [prefixState, State.readReg64, State.readReg32, State.writeReg32,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    image0, image1, image2, image, running, entryPC, BitVec.add_assoc]
  all_goals first | apply image0 | apply image1 | apply image2

/-- Fetched ARM64 execution from the stated initial code, access and separation grants. -/
theorem fetched_call (base : BitVec 64) (s : State) (value : UInt64)
    (image : HasImage base s.mem) (running : s.status = .Running) (entryPC : s.pc = base)
    (input : s.mem.read64 (s.readReg64 .x0) = value.toBitVec)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true)
    (apart0 : ∀ j, j < 32 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 32 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ j, j < 32 → s.readReg64 .x1 + 2 ≠ base + BitVec.ofNat 64 j) :
    ∃ final, Steps (program base) 8 s final ∧
      final.mem = s.mem.writeBytes (s.readReg64 .x1) ((encode value).map UInt8.toBitVec) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = .Running ∧
      (∀ address, address ≠ s.readReg64 .x1 → address ≠ s.readReg64 .x1 + 1 →
        address ≠ s.readReg64 .x1 + 2 → final.mem.read8 address = s.mem.read8 address) ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → final.regs.read i = s.regs.read i) := by
  have ready := ready_from_entry base s image running entryPC readable w0 w1 w2 apart0 apart1 apart2
  have fetched := fetched_call_of_ready base s ready readable w0 w1 w2
  have effects := whole_call base s readable w0 w1 w2
  refine ⟨execute base s, fetched.1, whole_call_reference_u64 base s value input readable w0 w1 w2,
    fetched.2.1, fetched.2.2.1, fetched.2.2.2.1, effects.2.2.2.2.1.trans running, ?_, fetched.2.2.2.2⟩
  intro address d0 d1 d2
  exact whole_call_frame base s address readable w0 w1 w2 d0 d1 d2

theorem entry_grants (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    s.mem.canRead (s.readReg64 .x0) 4 = true ∧
    s.mem.canWrite (s.readReg64 .x1) 1 = true ∧
    s.mem.canWrite (s.readReg64 .x1 + 1) 1 = true ∧
    s.mem.canWrite (s.readReg64 .x1 + 2) 1 = true := by
  have r := entry.readable
  have w := entry.writable
  simp [Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree] at r w ⊢
  simp_all [BitVec.add_assoc]

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem entry_replay (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    Steps (program base) 8 s (execute base s) := by
  obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
  have apart0 : ∀ j, j < 32 → s.readReg64 .x1 ≠ base + BitVec.ofNat 64 j := by
    intro j h
    simpa using entry.outputCodeDisjoint 0 j (by decide) h
  have apart1 : ∀ j, j < 32 → s.readReg64 .x1 + 1 ≠ base + BitVec.ofNat 64 j := by
    intro j h
    simpa using entry.outputCodeDisjoint 1 j (by decide) h
  have apart2 : ∀ j, j < 32 → s.readReg64 .x1 + 2 ≠ base + BitVec.ofNat 64 j := by
    intro j h
    simpa using entry.outputCodeDisjoint 2 j (by decide) h
  have ready := ready_from_entry base s entry.image entry.running entry.entryPC readable w0 w1 w2 apart0 apart1 apart2
  simpa [prefix_complete] using replay_ready base s ready

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem expectedState_eq (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    execute base s = expectedState s := by
  obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
  rw [← prefix_complete]
  change (program base).evalInst (.ret .lr) (prefixState base s 7) = _
  rw [doReturn, prefix_seven, prefix_six base s readable w0 w1 w2,
    prefix_five base s readable w0 w1, prefix_four, prefix_three base s readable w0,
    prefix_two, prefix_one base s readable]
  have sh16 (v : BitVec 32) : (v.zeroExtend 64 >>> 16).truncate 8 = (v >>> 16).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  have sh8 (v : BitVec 32) : (v.zeroExtend 64 >>> 8).truncate 8 = (v >>> 8).truncate 8 := by
    ext i hi
    simp [BitVec.getElem_setWidth] <;> omega
  simp [expectedState, State.readReg64, State.writeReg32, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, State.readReg32, RegFile.read, RegFile.write, sh16, sh8]
  funext i
  split <;> simp_all

theorem entry_reference (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    resultBytes (execute base s) (s.readReg64 .x1) =
      encode (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat) := by
  obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
  let value := UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat
  have input : s.mem.read64 (s.readReg64 .x0) = value.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [value]
  have memory := whole_call_reference_u64 base s value input readable w0 w1 w2
  have bits := reference_bits value
  apply (List.map_inj_right (fun _ _ h => UInt8.toBitVec_inj.mp h)).mp
  rw [resultBytes, memory, bits]
  simp [Memory.writeBytes, Memory.write8, Memory.read8, BitVec.add_assoc,
    UInt8.toBitVec_ofNat', ← BitVec.ofNat_toNat 8 (value.toBitVec >>> 16),
    ← BitVec.ofNat_toNat 8 (value.toBitVec >>> 8), ← BitVec.ofNat_toNat 8 value.toBitVec,
    BitVec.toNat_ushiftRight]
  repeat' first | constructor | (apply BitVec.eq_of_toNat_eq <;> simp)

end Quic.Put24.ARM64
