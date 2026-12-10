import LeanRV64D.InstsEnd
import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.Put24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource
private abbrev r : BitVec 5 → regidx := .Regidx

def put (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

/-- Candidate bytes in little-endian order. Artifact correspondence is checked separately. -/
def imageBytes : List (BitVec 8) :=
  [0x10, 0x61, 0x93, 0x52, 0x06, 0x01, 0x23, 0x80, 0x55, 0x00,
   0x93, 0x52, 0x86, 0x00, 0xa3, 0x80, 0x55, 0x00, 0x23, 0x81,
   0xc5, 0x00, 0x01, 0x45, 0x82, 0x80]

def executeSite : instruction → SailM ExecutionResult
  | .C_LD (imm, .Cregidx src, .Cregidx dst) =>
      if imm = 0 ∧ src = 2 ∧ dst = 4 then execute_LOAD 0 (r 10) (r 12) false 8
      else pure (.Illegal_Instruction ())
  | .SHIFTIOP (amount, .Regidx src, .Regidx dst, .SRLI) =>
      if amount = 16 ∧ src = 12 ∧ dst = 5 then execute_SHIFTIOP 16 (r 12) (r 5) .SRLI
      else if amount = 8 ∧ src = 12 ∧ dst = 5 then execute_SHIFTIOP 8 (r 12) (r 5) .SRLI
      else pure (.Illegal_Instruction ())
  | .STORE (imm, .Regidx src, .Regidx dst, width) =>
      if imm = 0 ∧ src = 5 ∧ dst = 11 ∧ width = 1 then execute_STORE 0 (r 5) (r 11) 1
      else if imm = 1 ∧ src = 5 ∧ dst = 11 ∧ width = 1 then execute_STORE 1 (r 5) (r 11) 1
      else if imm = 2 ∧ src = 12 ∧ dst = 11 ∧ width = 1 then execute_STORE 2 (r 12) (r 11) 1
      else pure (.Illegal_Instruction ())
  | .C_LI (imm, .Regidx dst) =>
      if imm = 0 ∧ dst = 10 then execute_ITYPE 0 (r 0) (r 10) .ADDI
      else pure (.Illegal_Instruction ())
  | .C_JR (.Regidx src) =>
      if src = 1 then execute_JALR 0 (r 1) (r 0)
      else pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

/-- Fuel-bounded fetched retirement stops on the first failed retirement. -/
def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← Quic.RISCV64.LinuxRAM.retireFetched executeSite
      if retired then retireSteps n else pure false

/-- Reachable states after the load and first shift, before any store. -/
def afterLoad (s : Machine) (pc value : BitVec 64) : Machine :=
  put (put (put s .nextPC (pc + 2)) .x12 value) .PC (pc + 2)

def afterShift16 (s : Machine) (pc value : BitVec 64) : Machine :=
  put (put (put (afterLoad s pc value) .nextPC (pc + 6)) .x5 (value >>> 16)) .PC (pc + 6)

def afterStore0 (s : Machine) (pc value physical : BitVec 64) : Machine :=
  put (Quic.RISCV64.LinuxRAM.patchRAM (put (afterShift16 s pc value) .nextPC (pc + 10))
    physical ((value >>> 16).truncate 8)) .PC (pc + 10)

def afterShift8 (s : Machine) (pc value physical : BitVec 64) : Machine :=
  put (put (put (afterStore0 s pc value physical) .nextPC (pc + 14))
    .x5 (value >>> 8)) .PC (pc + 14)

def afterStore1 (s : Machine) (pc value physical0 physical1 : BitVec 64) : Machine :=
  put (Quic.RISCV64.LinuxRAM.patchRAM (put (afterShift8 s pc value physical0) .nextPC (pc + 18))
    physical1 ((value >>> 8).truncate 8)) .PC (pc + 18)

def afterStore2 (s : Machine) (pc value physical0 physical1 physical2 : BitVec 64) : Machine :=
  put (Quic.RISCV64.LinuxRAM.patchRAM (put (afterStore1 s pc value physical0 physical1) .nextPC (pc + 22))
    physical2 (value.truncate 8)) .PC (pc + 22)

def afterZero (s : Machine) (pc value physical0 physical1 physical2 : BitVec 64) : Machine :=
  put (put (put (afterStore2 s pc value physical0 physical1 physical2) .nextPC (pc + 24))
    .x10 0) .PC (pc + 24)

def afterReturn (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64) : Machine :=
  put (put (put (afterZero s pc value physical0 physical1 physical2) .nextPC (pc + 26))
    .nextPC target) .PC target

end Quic.Put24.RISCV64
