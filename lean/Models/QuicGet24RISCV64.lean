import LeanRV64D.InstsEnd
import Models.RISCV64LinuxRAM

noncomputable section

namespace Quic.Get24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

/-- Linux RV64GC instruction bytes, including compressed instructions. The
exact built and loaded image remains a separate artifact obligation. -/
def bytes : List UInt8 :=
  [0x83, 0x42, 0x05, 0x00, 0x03, 0x43, 0x15, 0x00,
   0x83, 0x43, 0x25, 0x00, 0xc2, 0x02, 0x22, 0x03,
   0xb3, 0xe2, 0x62, 0x00, 0xb3, 0xe2, 0x72, 0x00,
   0x23, 0xb0, 0x55, 0x00, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 8, 12, 14, 16, 20, 24, 28, 30]

def instructions : List instruction :=
  [.LOAD (0, .Regidx 10, .Regidx 5, true, 1),
   .LOAD (1, .Regidx 10, .Regidx 6, true, 1),
   .LOAD (2, .Regidx 10, .Regidx 7, true, 1),
   .C_SLLI (16, .Regidx 5), .C_SLLI (8, .Regidx 6),
   .RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .OR),
   .RTYPE (.Regidx 7, .Regidx 5, .Regidx 5, .OR),
   .STORE (0, .Regidx 5, .Regidx 11, 8),
   .C_LI (0, .Regidx 10), .C_JR (.Regidx 1)]

/-- Site-family dispatcher used by the fetched replay. Its correspondence to
Sail's full dispatch is a separate obligation; all other forms fail closed. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, .Regidx src, .Regidx dst, u, width) =>
      if imm = 0 ∧ src = 10 ∧ dst = 5 ∧ u ∧ width = 1 then
        execute_LOAD 0 (.Regidx 10) (.Regidx 5) true 1
      else if imm = 1 ∧ src = 10 ∧ dst = 6 ∧ u ∧ width = 1 then
        execute_LOAD 1 (.Regidx 10) (.Regidx 6) true 1
      else if imm = 2 ∧ src = 10 ∧ dst = 7 ∧ u ∧ width = 1 then
        execute_LOAD 2 (.Regidx 10) (.Regidx 7) true 1
      else pure (.Illegal_Instruction ())
  | .C_SLLI (amount, .Regidx dst) =>
      if amount = 16 ∧ dst = 5 then execute_SHIFTIOP 16 (.Regidx 5) (.Regidx 5) .SLLI
      else if amount = 8 ∧ dst = 6 then execute_SHIFTIOP 8 (.Regidx 6) (.Regidx 6) .SLLI
      else pure (.Illegal_Instruction ())
  | .RTYPE (.Regidx src, .Regidx first, .Regidx dst, .OR) =>
      if src = 6 ∧ first = 5 ∧ dst = 5 then execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .OR
      else if src = 7 ∧ first = 5 ∧ dst = 5 then execute_RTYPE (.Regidx 7) (.Regidx 5) (.Regidx 5) .OR
      else pure (.Illegal_Instruction ())
  | .STORE (imm, .Regidx src, .Regidx dst, width) =>
      if imm = 0 ∧ src = 5 ∧ dst = 11 ∧ width = 8 then
        execute_STORE 0 (.Regidx 5) (.Regidx 11) 8
      else pure (.Illegal_Instruction ())
  | .C_LI (imm, .Regidx dst) =>
      if imm = 0 ∧ dst = 10 then execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI
      else pure (.Illegal_Instruction ())
  | .C_JR (.Regidx src) =>
      if src = 1 then execute_JALR 0 (.Regidx 1) (.Regidx 0)
      else pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

/-- Fetched Sail retirement, stopping on any nonretiring instruction. -/
def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← Quic.RISCV64.LinuxRAM.retireFetched executeSite
      if retired then retireSteps n else pure false

end Quic.Get24.RISCV64
