import Models.QuicVput2ARM64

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

end Quic.Vput2.ARM64
