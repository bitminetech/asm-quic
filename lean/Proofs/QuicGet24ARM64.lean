import Models.QuicGet24ARM64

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

end Quic.Get24.ARM64
