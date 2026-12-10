import Arm64.Trusted.ISA.Semantics
import Std.Tactic.BVDecide

namespace Quic.Put24.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xb9400002, 0x53107c43, 0x39000023, 0x53087c43,
   0x39000423, 0x39000822, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W32 .W32 false .x2 (.Offset .x0 0),
   .bitfield .W32 .UBFM .x3 .x2 16 31,
   .str .B8 .x3 (.Offset .x1 0),
   .bitfield .W32 .UBFM .x3 .x2 8 31,
   .str .B8 .x3 (.Offset .x1 1),
   .str .B8 .x2 (.Offset .x1 2),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

theorem shift16 (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x3 .x2 16 31) s =
      (s.writeReg32 .x3 (s.readReg32 .x2 >>> 16)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg32]
  congr 2 <;> bv_decide

theorem shift8 (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W32 .UBFM .x3 .x2 8 31) s =
      (s.writeReg32 .x3 (s.readReg32 .x2 >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg, State.writeReg32]
  congr 2 <;> bv_decide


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

end Quic.Put24.ARM64
