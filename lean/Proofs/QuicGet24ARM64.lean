import Models.QuicGet24ARM64
import Reference.QuicGet24

namespace Quic.Get24.ARM64

open Arm64

/-- The pinned ARM model decodes each expected word as the intended instruction. -/
theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

/-- Under the explicit loader condition, the real ARM model fetches and
decodes each word to its corresponding instruction. -/
theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

/-- A running state with the expected image at an instruction address takes
the real ARM small-step transition for that decoded instruction. -/
theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (i : Fin words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

/-- The first load reads exactly the first input byte into W4. -/
theorem first_load (s : State) (base : BitVec 64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0)) s =
      (s.writeReg64 (.gpr 4) ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5) 1 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, readable,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC]

/-- A byte load at a fixed offset, for any destination general register. -/
theorem byte_load (s : State) (base offset : BitVec 64) (destination : BitVec 5)
    (readable : s.mem.canRead (s.readReg64 (.gpr 0) + offset) 1 = true) :
    (program base).evalInst
      (.ldr .W32 .B8 false (.gpr destination) (.Offset (.gpr 0) offset)) s =
      (s.writeReg64 (.gpr destination)
        ((s.mem.read8 (s.readReg64 (.gpr 0) + offset)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5 + offset) 1 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, readable,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC]

/-- The three consecutive byte loads preserve the pointer and read original memory. -/
theorem three_loads (s : State) (base : BitVec 64)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true) :
    let a := s.readReg64 (.gpr 0)
    let s1 := (s.writeReg64 (.gpr 4) ((s.mem.read8 a).zeroExtend 64)).advancePC
    let s2 := (s1.writeReg64 (.gpr 2) ((s.mem.read8 (a + 1)).zeroExtend 64)).advancePC
    let s3 := (s2.writeReg64 (.gpr 3) ((s.mem.read8 (a + 2)).zeroExtend 64)).advancePC
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0)) s = s1 ∧
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 2) (.Offset (.gpr 0) 1)) s1 = s2 ∧
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 2)) s2 = s3 := by
  dsimp only
  constructor
  · exact first_load s base h0
  constructor
  · have h := byte_load (s.writeReg64 (.gpr 4)
        ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC base 1 2
    simpa [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using h h1
  · have h := byte_load (((s.writeReg64 (.gpr 4)
        ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC).writeReg64 (.gpr 2)
        ((s.mem.read8 (s.readReg64 (.gpr 0) + 1)).zeroExtend 64)).advancePC base 2 3
    simpa [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using h h2

/-- The 64-bit output store writes to X1 when its full span is writable. -/
theorem output_store (s : State) (base : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 4) (.Offset (.gpr 1) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 4)))).advancePC := by
  change s.mem.canWrite (s.regs.read 1#5) 8 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, writable, State.readReg64]

/-- The shift is the pinned model's 32-bit UBFM operation. -/
theorem shift_high (s : State) (base : BitVec 64) :
    (program base).evalInst (.bitfield .W32 .UBFM (.gpr 4) (.gpr 4) 16 15) s =
      (s.writeReg .W32 (.gpr 4)
        (evalBitfield .W32 .UBFM (s.readReg .W32 (.gpr 4))
          (s.readReg .W32 (.gpr 4)) 16 15)).advancePC := by
  rfl

/-- Both ORR instructions use the same modeled shifted-register operation. -/
theorem or_shifted (s : State) (base : BitVec 64) (source : BitVec 5) (amount : Nat) :
    (program base).evalInst (.logicalShift .W32 .ORR (.gpr 4) (.gpr 4)
        (.gpr source) .LSL amount) s =
      (s.writeReg .W32 (.gpr 4)
        (evalLogical .W32 .ORR (s.readReg .W32 (.gpr 4))
          (shiftVal .W32 (s.readReg .W32 (.gpr source)) .LSL amount) s.pstate).1).advancePC := by
  rfl

theorem shift_high_value (s : State) (base : BitVec 64) :
    (program base).evalInst (.bitfield .W32 .UBFM (.gpr 4) (.gpr 4) 16 15) s =
      (s.writeReg .W32 (.gpr 4)
        (((((s.readReg .W32 (.gpr 4)).truncate 32).zeroExtend 64 <<< 16).truncate 32).zeroExtend 64)).advancePC := by
  rfl

/-- MOVZ establishes the ABI success status in X0. -/
theorem clear_status (s : State) (base : BitVec 64) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s =
      (s.writeReg64 (.gpr 0) 0).advancePC := by
  rfl

/-- Arithmetic leaves the input/output pointers, link register, stack and
memory untouched. -/
theorem arithmetic_frame (s : State) (base : BitVec 64) :
    let t := arithmetic base s
    t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
    t.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
    t.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp [arithmetic, Program.evalInst, execInstWithSvc, evalLogical, State.readReg64,
    State.readReg32, State.readReg, State.writeReg, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write]

/-- The arithmetic block forms the big-endian word in W4. -/
theorem arithmetic_result (s : State) (base : BitVec 64) :
    (arithmetic base s).readReg64 (.gpr 4) =
      (((s.readReg32 (.gpr 4) <<< 16) |||
        (s.readReg32 (.gpr 2) <<< 8) ||| s.readReg32 (.gpr 3)).zeroExtend 64) := by
  simp [arithmetic, Program.evalInst, execInstWithSvc, evalLogical, evalBitfield,
    shiftVal, shift32, State.readReg64, State.readReg32, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

/-- The leaf returns to its link register without modifying other state. -/
theorem return_to_link (s : State) (base : BitVec 64) :
    (program base).evalInst (.ret (.gpr 30)) s = s.setPC (s.readReg64 (.gpr 30)) := by
  rfl

set_option linter.unusedSimpArgs false in
private theorem bytes_combine (a b c : BitVec 8) :
    ((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8) ||| c.zeroExtend 32) =
      ((a ++ b) ++ c).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = ((a ++ b) ++ c)[_]
  all_goals rw [BitVec.getElem_append] <;> simp [BitVec.getElem_append]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b c : BitVec 8) : ((a ++ b) ++ c).zeroExtend 64 =
    BitVec.ofNat 64 (65536 * a.toNat + 256 * b.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64), BitVec.toNat_ofNat]
  change ((a ++ b) ++ c).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- The three-register arithmetic agrees with ETHLIB for byte-valued inputs. -/
theorem arithmetic_reference (s : State) (base : BitVec 64) (a b c : BitVec 8)
    (ha : s.readReg32 (.gpr 4) = a.zeroExtend 32)
    (hb : s.readReg32 (.gpr 2) = b.zeroExtend 32)
    (hc : s.readReg32 (.gpr 3) = c.zeroExtend 32) :
    (arithmetic base s).readReg64 (.gpr 4) =
      BitVec.ofNat 64 (Quic.Get24.reference (UInt8.ofBitVec a)
        (UInt8.ofBitVec b) (UInt8.ofBitVec c)) := by
  rw [arithmetic_result, ha, hb, hc, bytes_combine, Quic.Get24.reference_eq]
  simpa using append_value a b c

/-- The loaded input bytes, after the arithmetic block, produce the ETHLIB value. -/
theorem loads_arithmetic_reference (s : State) (base : BitVec 64) :
    (arithmetic base (afterLoads s)).readReg64 (.gpr 4) =
      BitVec.ofNat 64 (Quic.Get24.reference
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0))))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 1)))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 2)))) := by
  apply arithmetic_reference
  all_goals simp [afterLoads, State.readReg32, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write]

/-- The final three decoded operations write the result, clear X0, and return. -/
theorem finish_effect (s : State) (base : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    let t := finish base s
    t.mem = s.mem.write64 (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 4)) ∧
    t.readReg64 (.gpr 0) = 0 ∧ t.pc = s.readReg64 (.gpr 30) ∧
    t.sp = s.sp ∧ t.status = s.status := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [output_store s base writable, clear_status, return_to_link]
  simp [State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    State.setPC, RegFile.read, RegFile.write]

/-- Composed instruction effect, assuming the three loads have succeeded.
This is not yet a fetched-execution or complete ABI theorem. -/
theorem composed_effect (s : State) (base : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    let t := finish base (arithmetic base (afterLoads s))
    t.mem = s.mem.write64 (s.readReg64 (.gpr 1))
      (BitVec.ofNat 64 (Quic.Get24.reference
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0))))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 1)))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 2))))) ∧
    t.readReg64 (.gpr 0) = 0 ∧ t.pc = s.readReg64 (.gpr 30) ∧
    t.sp = s.sp ∧ t.status = s.status := by
  have frame := arithmetic_frame (afterLoads s) base
  have grant : (arithmetic base (afterLoads s)).mem.canWrite
      ((arithmetic base (afterLoads s)).readReg64 (.gpr 1)) 8 = true := by
    rw [frame.2.2.2.2.1, frame.2.1]
    simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write] using writable
  have result := finish_effect (arithmetic base (afterLoads s)) base grant
  rw [frame.2.2.2.2.1, frame.2.1, loads_arithmetic_reference,
    frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.2] at result
  simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write] using result

/-- Under the three read grants, executing the decoded list reaches the
composed post-load state. No instruction fetch claim is made here. -/
theorem executeDecoded_composed (s : State) (base : BitVec 64)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true) :
    executeDecoded base s = finish base (arithmetic base (afterLoads s)) := by
  have loads := three_loads s base h0 h1 h2
  dsimp only at loads
  simp only [executeDecoded, instructions, List.foldl_cons, List.foldl_nil]
  rw [loads.1, loads.2.1, loads.2.2]
  rfl

/-- Scoped decoded-list result; fetch, full ABI and frame remain separate. -/
theorem executeDecoded_effect (s : State) (base : BitVec 64)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    let t := executeDecoded base s
    t.mem = s.mem.write64 (s.readReg64 (.gpr 1))
      (BitVec.ofNat 64 (Quic.Get24.reference
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0))))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 1)))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 2))))) ∧
    t.readReg64 (.gpr 0) = 0 ∧ t.pc = s.readReg64 (.gpr 30) ∧
    t.sp = s.sp ∧ t.status = s.status := by
  rw [executeDecoded_composed s base h0 h1 h2]
  exact composed_effect s base writable

theorem prefix_next (base : BitVec 64) (s : State) (i : Fin words.length) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt))
      (executePrefix base s i.val) = executePrefix base s (i.val + 1) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with h | h | h | h | h | h | h | h | h <;>
    simp [executePrefix, instructions, h]

/-- One transition at a prefix, conditional on its running state and image.
Eliminating these intermediate-state premises is a separate obligation. -/
theorem step_prefix (base : BitVec 64) (s : State) (i : Fin words.length)
    (loaded : HasImage base (executePrefix base s i.val).mem)
    (running : (executePrefix base s i.val).status = .Running)
    (pc : (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) (executePrefix base s i.val) (executePrefix base s (i.val + 1)) := by
  rw [← prefix_next base s i]
  exact step_instruction loaded running i pc

/-- Nine real fetched steps, conditional on the explicit intermediate loader,
running, and PC facts. These premises have not yet been discharged from entry. -/
theorem replay_conditional (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Steps (program base) s (executeDecoded base s) := by
  have one (i : Fin words.length) := step_prefix base s i (ready i).1 (ready i).2.1 (ready i).2.2
  have run : Steps (program base) (executePrefix base s 0) (executePrefix base s 9) := by
    refine .step (one ⟨0, by decide⟩) ?_
    refine .step (one ⟨1, by decide⟩) ?_
    refine .step (one ⟨2, by decide⟩) ?_
    refine .step (one ⟨3, by decide⟩) ?_
    refine .step (one ⟨4, by decide⟩) ?_
    refine .step (one ⟨5, by decide⟩) ?_
    refine .step (one ⟨6, by decide⟩) ?_
    refine .step (one ⟨7, by decide⟩) ?_
    refine .step (one ⟨8, by decide⟩) ?_
    exact .refl _
  simpa [executePrefix, executeDecoded, instructions] using run

/-- A separated byte store preserves the loaded code image. Adapted from the
shared put24 ARM64 proof; the image here has nine words. -/
theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 36 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 9 := i.isLt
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

/-- An eight-byte output store preserves every instruction word when the
output is separated from all 36 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 36 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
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

theorem prefix_one (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true) :
    executePrefix base s 1 =
      (s.writeReg64 (.gpr 4) ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC := by
  simpa [executePrefix, instructions] using first_load s base h0

theorem prefix_two (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true) :
    executePrefix base s 2 =
      ((executePrefix base s 1).writeReg64 (.gpr 2)
        ((s.mem.read8 (s.readReg64 (.gpr 0) + 1)).zeroExtend 64)).advancePC := by
  have h := byte_load (executePrefix base s 1) base 1 2
  rw [prefix_one base s h0] at h ⊢
  have r : ((s.writeReg64 (.gpr 4) ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC).mem.canRead
      (((s.writeReg64 (.gpr 4) ((s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64)).advancePC).readReg64 (.gpr 0) + 1) 1 = true := by
    simpa [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using h1
  have n := prefix_next base s ⟨1, by decide⟩
  simp only [instructions] at n
  rw [prefix_one base s h0] at n
  simpa [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using (n.symm.trans (h r))

theorem prefix_six (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true) :
    executePrefix base s 6 = arithmetic base (afterLoads s) := by
  have loads := three_loads s base h0 h1 h2
  dsimp only at loads
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
  rw [loads.1, loads.2.1, loads.2.2]
  rfl

theorem prefix_three (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true) :
    executePrefix base s 3 = afterLoads s := by
  have loads := three_loads s base h0 h1 h2
  dsimp only at loads
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
  rw [loads.1, loads.2.1, loads.2.2]
  rfl

theorem prefix_four (base : BitVec 64) (s : State) :
    executePrefix base s 4 =
      ((executePrefix base s 3).writeReg .W32 (.gpr 4)
        (evalBitfield .W32 .UBFM ((executePrefix base s 3).readReg .W32 (.gpr 4))
          ((executePrefix base s 3).readReg .W32 (.gpr 4)) 16 15)).advancePC := by
  have h := prefix_next base s ⟨3, by decide⟩
  change (program base).evalInst (.bitfield .W32 .UBFM (.gpr 4) (.gpr 4) 16 15)
    (executePrefix base s 3) = executePrefix base s 4 at h
  rw [shift_high] at h
  exact h.symm

theorem prefix_five (base : BitVec 64) (s : State) :
    executePrefix base s 5 =
      ((executePrefix base s 4).writeReg .W32 (.gpr 4)
        (evalLogical .W32 .ORR ((executePrefix base s 4).readReg .W32 (.gpr 4))
          (shiftVal .W32 ((executePrefix base s 4).readReg .W32 (.gpr 2)) .LSL 8)
          (executePrefix base s 4).pstate).1).advancePC := by
  have h := prefix_next base s ⟨4, by decide⟩
  change (program base).evalInst (.logicalShift .W32 .ORR (.gpr 4) (.gpr 4)
    (.gpr 2) .LSL 8) (executePrefix base s 4) = executePrefix base s 5 at h
  rw [or_shifted] at h
  exact h.symm

theorem prefix_seven (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    executePrefix base s 7 =
      ((executePrefix base s 6).setMem ((executePrefix base s 6).mem.write64
        ((executePrefix base s 6).readReg64 (.gpr 1))
        ((executePrefix base s 6).readReg64 (.gpr 4)))).advancePC := by
  have grant : (executePrefix base s 6).mem.canWrite
      ((executePrefix base s 6).readReg64 (.gpr 1)) 8 = true := by
    rw [prefix_six base s h0 h1 h2]
    have frame := arithmetic_frame (afterLoads s) base
    rw [frame.2.2.2.2.1, frame.2.1]
    simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write] using writable
  have h := prefix_next base s ⟨6, by decide⟩
  change (program base).evalInst (.str .X64 (.gpr 4) (.Offset (.gpr 1) 0))
    (executePrefix base s 6) = executePrefix base s 7 at h
  rw [output_store _ base grant] at h
  exact h.symm

theorem prefix_eight (base : BitVec 64) (s : State) :
    executePrefix base s 8 = ((executePrefix base s 7).writeReg64 (.gpr 0) 0).advancePC := by
  have h := prefix_next base s ⟨7, by decide⟩
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0)
    (executePrefix base s 7) = executePrefix base s 8 at h
  rw [clear_status] at h
  exact h.symm

set_option maxHeartbeats 3000000 in
/-- Entry conditions establish the machine and image facts needed at each
fetched instruction, including after the separated output store. -/
theorem ready_from_entry (base : BitVec 64) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 36 →
      s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have stored (v : BitVec 64) : HasImage base (s.mem.write64 (s.readReg64 (.gpr 1)) v) :=
    preserveImage64 image apart v
  change ∀ v, HasImage base (s.mem.write64 (s.regs.regs 1#5) v) at stored
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with z | z | z | z | z | z | z | z | z <;> rw [z]
  all_goals try simp only [prefix_eight, prefix_seven base s h0 h1 h2 writable,
    prefix_six base s h0 h1 h2, prefix_five, prefix_four,
    prefix_three base s h0 h1 h2, prefix_two base s h0 h1, prefix_one base s h0]
  all_goals simp [executePrefix, afterLoads, arithmetic, instructions, Program.evalInst,
    execInstWithSvc, evalLogical, State.readReg64, State.readReg32, State.readReg,
    State.writeReg, State.writeReg64, State.setMem, State.advancePC, RegFile.read,
    RegFile.write, BitVec.add_assoc, image, stored, running, pc]

/-- Actual ARM64 fetched execution and scoped reference effect from entry.
Full ABI, memory-frame, trace and artifact obligations remain separate. -/
theorem fetched_effect (base : BitVec 64) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 36 →
      s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    Steps (program base) s (executeDecoded base s) ∧
    (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1))
      (BitVec.ofNat 64 (Quic.Get24.reference
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0))))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 1)))
        (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 2))))) ∧
    (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧
    (executeDecoded base s).pc = s.readReg64 (.gpr 30) ∧
    (executeDecoded base s).sp = s.sp ∧ (executeDecoded base s).status = .Running := by
  have ready := ready_from_entry base s image running pc h0 h1 h2 writable apart
  have result := executeDecoded_effect s base h0 h1 h2 writable
  exact ⟨replay_conditional base s ready, result.1, result.2.1, result.2.2.1,
    result.2.2.2.1, result.2.2.2.2.trans running⟩

private theorem read8_write8_ne (m : Memory) (pointer address : BitVec 64) (value : BitVec 8)
    (outside : address ≠ pointer) : (m.write8 pointer value).read8 address = m.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

/-- Writing a 64-bit output does not alter any byte outside its eight-byte span. -/
theorem write64_frame (m : Memory) (pointer address value : BitVec 64)
    (outside : ∀ i, i < 8 → address ≠ pointer + BitVec.ofNat 64 i) :
    (m.write64 pointer value).read8 address = m.read8 address := by
  simp only [Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ _ _ (by simpa using outside 7 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 6 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 5 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 4 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 3 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 2 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 1 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 0 (by decide))]

set_option maxHeartbeats 3000000 in
/-- All integer registers other than the four caller-clobbered registers used
by this leaf retain their initial values. -/
theorem decoded_register_frame (base : BitVec 64) (s : State) (i : BitVec 5)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true)
    (i0 : i ≠ 0) (i2 : i ≠ 2) (i3 : i ≠ 3) (i4 : i ≠ 4) :
    (executeDecoded base s).regs.read i = s.regs.read i := by
  rw [executeDecoded_composed s base h0 h1 h2]
  have frame := arithmetic_frame (afterLoads s) base
  have grant : (arithmetic base (afterLoads s)).mem.canWrite
      ((arithmetic base (afterLoads s)).readReg64 (.gpr 1)) 8 = true := by
    rw [frame.2.2.2.2.1, frame.2.1]
    simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write] using writable
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [output_store _ base grant, clear_status, return_to_link]
  have g0 : i ≠ (0#5) := i0
  have g2 : i ≠ (2#5) := i2
  have g3 : i ≠ (3#5) := i3
  have g4 : i ≠ (4#5) := i4
  simp [arithmetic, afterLoads, Program.evalInst, execInstWithSvc, evalLogical,
    State.readReg, State.readReg32, State.writeReg, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, g0, g2, g3, g4]

set_option maxHeartbeats 3000000 in
/-- The leaf preserves all modeled ambient state, including vector registers,
flags, stack, system state and the model's external-event trace. -/
theorem decoded_ambient (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    ambient (executeDecoded base s) = ambient s := by
  rw [executeDecoded_composed s base h0 h1 h2]
  have frame := arithmetic_frame (afterLoads s) base
  have grant : (arithmetic base (afterLoads s)).mem.canWrite
      ((arithmetic base (afterLoads s)).readReg64 (.gpr 1)) 8 = true := by
    rw [frame.2.2.2.2.1, frame.2.1]
    simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write] using writable
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [output_store _ base grant, clear_status, return_to_link]
  simp [ambient, arithmetic, afterLoads, Program.evalInst, execInstWithSvc, evalLogical,
    State.readReg, State.readReg32, State.writeReg, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.write]

set_option maxHeartbeats 3000000 in
/-- The architectural observations consist of fixed instruction addresses,
three one-byte reads and one eight-byte write. -/
theorem modeledTrace_fixed (base : BitVec 64) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true)
    (h2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 36 →
      s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) := by
  have ready := ready_from_entry base s image running pc h0 h1 h2 writable apart
  have pc0 : (executePrefix base s 0).pc = base + 0 := by
    simpa using (ready ⟨0, by decide⟩).2.2
  have pc1 : (executePrefix base s 1).pc = base + 4 := by
    simpa using (ready ⟨1, by decide⟩).2.2
  have pc2 : (executePrefix base s 2).pc = base + 8 := by
    simpa using (ready ⟨2, by decide⟩).2.2
  have pc3 : (executePrefix base s 3).pc = base + 12 := by
    simpa using (ready ⟨3, by decide⟩).2.2
  have pc4 : (executePrefix base s 4).pc = base + 16 := by
    simpa using (ready ⟨4, by decide⟩).2.2
  have pc5 : (executePrefix base s 5).pc = base + 20 := by
    simpa using (ready ⟨5, by decide⟩).2.2
  have pc6 : (executePrefix base s 6).pc = base + 24 := by
    simpa using (ready ⟨6, by decide⟩).2.2
  have pc7 : (executePrefix base s 7).pc = base + 28 := by
    simpa using (ready ⟨7, by decide⟩).2.2
  have pc8 : (executePrefix base s 8).pc = base + 32 := by
    simpa using (ready ⟨8, by decide⟩).2.2
  have a1 : (executePrefix base s 1).readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := by
    rw [prefix_one base s h0]
    simp [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have a2 : (executePrefix base s 2).readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := by
    rw [prefix_two base s h0 h1, prefix_one base s h0]
    simp [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have out6 : (executePrefix base s 6).readReg64 (.gpr 1) = s.readReg64 (.gpr 1) := by
    rw [prefix_six base s h0 h1 h2, (arithmetic_frame (afterLoads s) base).2.1]
    simp [afterLoads, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have a0 : (executePrefix base s 0).readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := rfl
  change (executePrefix base s 0).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) at a0
  change (executePrefix base s 1).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) at a1
  change (executePrefix base s 2).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) at a2
  change (executePrefix base s 6).readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) at out6
  change [observe (executePrefix base s 0) instructions[0]!,
    observe (executePrefix base s 1) instructions[1]!,
    observe (executePrefix base s 2) instructions[2]!,
    observe (executePrefix base s 3) instructions[3]!,
    observe (executePrefix base s 4) instructions[4]!,
    observe (executePrefix base s 5) instructions[5]!,
    observe (executePrefix base s 6) instructions[6]!,
    observe (executePrefix base s 7) instructions[7]!,
    observe (executePrefix base s 8) instructions[8]!] = _
  simp [expectedTrace, observe, instructions, pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, a0, a1, a2, out6]

theorem counted_replay_conditional (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    CountedSteps (program base) 9 s (executeDecoded base s) := by
  have one (i : Fin words.length) := step_prefix base s i (ready i).1 (ready i).2.1 (ready i).2.2
  have run : CountedSteps (program base) 9 (executePrefix base s 0) (executePrefix base s 9) := by
    refine .next (one ⟨0, by decide⟩) ?_
    refine .next (one ⟨1, by decide⟩) ?_
    refine .next (one ⟨2, by decide⟩) ?_
    refine .next (one ⟨3, by decide⟩) ?_
    refine .next (one ⟨4, by decide⟩) ?_
    refine .next (one ⟨5, by decide⟩) ?_
    refine .next (one ⟨6, by decide⟩) ?_
    refine .next (one ⟨7, by decide⟩) ?_
    refine .next (one ⟨8, by decide⟩) ?_
    exact .zero _
  simpa [executePrefix, executeDecoded, instructions] using run

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']

end Quic.Get24.ARM64
