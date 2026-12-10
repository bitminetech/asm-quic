import LeanRV64D.InstsEnd
import Models.RISCV64LinuxRAM

noncomputable section

namespace Quic.Put16.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

/-- Linux RV64GC object bytes, including compressed instructions; binding to
an exact executable is a separate obligation. -/
def bytes : List UInt8 :=
  [0x03, 0x66, 0x05, 0x00, 0x21, 0x82, 0x23, 0x80, 0xc5, 0x00,
   0x03, 0x46, 0x05, 0x00, 0xa3, 0x80, 0xc5, 0x00, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 6, 10, 14, 18, 20]

/-- Site-family dispatcher; its correspondence to Sail's full dispatcher is
an additional proof or trust obligation. Unsupported forms fail closed. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, .Regidx src, .Regidx dst, u, width) =>
      if imm = 0 ∧ src = 10 ∧ dst = 12 ∧ u ∧ width = 4 then
        execute_LOAD 0 (.Regidx 10) (.Regidx 12) true 4
      else if imm = 0 ∧ src = 10 ∧ dst = 12 ∧ u ∧ width = 1 then
        execute_LOAD 0 (.Regidx 10) (.Regidx 12) true 1
      else pure (.Illegal_Instruction ())
  | .C_SRLI (amount, .Cregidx dst) =>
      if amount = 8 ∧ dst = 4 then execute_SHIFTIOP 8 (.Regidx 12) (.Regidx 12) .SRLI
      else pure (.Illegal_Instruction ())
  | .STORE (imm, .Regidx src, .Regidx dst, width) =>
      if imm = 0 ∧ src = 12 ∧ dst = 11 ∧ width = 1 then
        execute_STORE 0 (.Regidx 12) (.Regidx 11) 1
      else if imm = 1 ∧ src = 12 ∧ dst = 11 ∧ width = 1 then
        execute_STORE 1 (.Regidx 12) (.Regidx 11) 1
      else pure (.Illegal_Instruction ())
  | .C_LI (imm, .Regidx dst) =>
      if imm = 0 ∧ dst = 10 then execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI
      else pure (.Illegal_Instruction ())
  | .C_JR (.Regidx src) =>
      if src = 1 then execute_JALR 0 (.Regidx 1) (.Regidx 0)
      else pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

/-- Explicit first three retired states, independent of proof candidates. -/
def afterLoad32 (s : Quic.RISCV64.LinuxRAM.RAMMachine) (pc value : BitVec 64) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)) .x12 value)
    .PC (pc + 4#64)

def afterShift8 (s : Quic.RISCV64.LinuxRAM.RAMMachine) (pc value : BitVec 64) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 6#64)) .x12 (value >>> 8))
    .PC (pc + 6#64)

def afterStore0 (s : Quic.RISCV64.LinuxRAM.RAMMachine)
    (pc physical : BitVec 64) (byte : BitVec 8) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.patchRAM (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 10#64)) physical byte)
    .PC (pc + 10#64)

def afterLoad8 (s : Quic.RISCV64.LinuxRAM.RAMMachine) (pc value : BitVec 64) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 14#64)) .x12 value)
    .PC (pc + 14#64)

def afterStore1 (s : Quic.RISCV64.LinuxRAM.RAMMachine)
    (pc physical : BitVec 64) (byte : BitVec 8) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.patchRAM (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 18#64)) physical byte)
    .PC (pc + 18#64)

def afterZero (s : Quic.RISCV64.LinuxRAM.RAMMachine) (pc : BitVec 64) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 20#64)) .x10 0)
    .PC (pc + 20#64)

def afterReturn (s : Quic.RISCV64.LinuxRAM.RAMMachine) (pc target : BitVec 64) :=
  Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 22#64)) .nextPC target)
    .PC target

/-- State obtained by all seven instruction effects. -/
def expectedState (s : Quic.RISCV64.LinuxRAM.RAMMachine)
    (pc value32 value8 firstPhysical secondPhysical target : BitVec 64) :=
  afterReturn (afterZero
    (afterStore1 (afterLoad8
      (afterStore0 (afterShift8 (afterLoad32 s pc value32) pc value32) pc firstPhysical
        ((value32 >>> 8).truncate 8)) pc value8) pc secondPhysical (value8.truncate 8)) pc) pc target

/-- Repeated fetched retirement stops on the first non-retiring instruction. -/
def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← Quic.RISCV64.LinuxRAM.retireFetched executeSite
      if retired then retireSteps n else pure false

end Quic.Put16.RISCV64
