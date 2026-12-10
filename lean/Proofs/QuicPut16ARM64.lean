import Models.QuicPut16ARM64
import Std.Tactic.BVDecide

namespace Quic.Put16.ARM64

open Arm64

/-- The modeled bitfield instruction shifts the low word right by one byte. -/
theorem eval_shift (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x2 .x2 8 31) s =
      (s.writeReg32 .x2 (s.readReg32 .x2 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg,
    State.writeReg, State.writeReg32]
  congr 2 <;> bv_decide

/-- The first instruction reads the low four bytes of the input. -/
theorem eval_load32 (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x2 (.Offset .x0 0)) s =
      (s.writeReg .W32 .x2 (s.mem.readSized .W32 false (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, readable]

/-- The second load reads the least significant byte of the input. -/
theorem eval_load8 (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false .x2 (.Offset .x0 0)) s =
      (s.writeReg .W32 .x2 (s.mem.readSized .B8 false (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, readable]

/-- Each modeled store writes a single byte at the selected output offset. -/
theorem eval_store (base : BitVec 64) (s : State) (offset : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 .x1 + offset) 1 = true) :
    (program base).evalInst (.str .B8 .x2 (.Offset .x1 offset)) s =
      (s.setMem (s.mem.writeSized .B8 (s.readReg64 .x1 + offset)
        (s.readReg64 .x2))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x1 + offset) 1) then _ else _) = _
  rw [writable]
  rfl

/-- The modeled status-setting instruction clears the return register. -/
theorem eval_status (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl

/-- The modeled return branches to the caller's link register. -/
theorem eval_return (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

end Quic.Put16.ARM64
