import Models.AsmCrypto.DataAccess
import Models.AsmCrypto.ARM64

namespace Crypto.ARM64.Imported

def dataAccesses (instruction : Arm64.Instr) (s : Arm64.State) : List DataAccess :=
  match instruction with
  | .ldr _ size _ _ addr => [⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩]
  | .str size _ addr => [⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩]
  | .ldp w signed _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 := if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
      let size : Arm64.MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
      [⟨false, ea, size.bytes⟩, ⟨false, ea + step, size.bytes⟩]
  | .stp w _ _ addr =>
      let ea := (Arm64.evalAddrMode s addr).1
      let step : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
      let size : Arm64.MemWidth := match w with | .W32 => .W32 | .W64 => .X64
      [⟨true, ea, size.bytes⟩, ⟨true, ea + step, size.bytes⟩]
  | _ => []

structure InstructionObservation where
  pc : BitVec 64
  nextPC : BitVec 64
  sp : BitVec 64
  nextSP : BitVec 64
  accesses : List DataAccess
  deriving DecidableEq

def instructionObservation (instruction : Arm64.Instr) (s : Arm64.State) : InstructionObservation :=
  let after := Arm64.execInstWithSvc Arm64.noSyscalls instruction s
  ⟨s.pc, after.pc, s.sp, after.sp, dataAccesses instruction s⟩

end Crypto.ARM64.Imported
