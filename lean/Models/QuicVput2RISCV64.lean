import LeanRV64D.InstsEnd
import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.Vput2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource
private abbrev r : BitVec 5 → regidx := .Regidx

def put (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

/-- Candidate bytes in little-endian order. Artifact correspondence is checked separately. -/
def imageBytes : List (BitVec 8) :=
  [0x10, 0x61, 0x93, 0x56, 0x86, 0x00, 0x93, 0xe6, 0x06, 0x04,
   0x23, 0x80, 0xd5, 0x00, 0xa3, 0x80, 0xc5, 0x00, 0x01, 0x45, 0x82, 0x80]

/-- Fail closed outside the exact decoded helper instructions. -/
def executeSite : instruction → SailM ExecutionResult
  | .C_LD (imm, .Cregidx src, .Cregidx dst) =>
      if imm = 0 ∧ src = 2 ∧ dst = 4 then execute_LOAD 0 (r 10) (r 12) false 8
      else pure (.Illegal_Instruction ())
  | .SHIFTIOP (amount, .Regidx src, .Regidx dst, .SRLI) =>
      if amount = 8 ∧ src = 12 ∧ dst = 13 then execute_SHIFTIOP 8 (r 12) (r 13) .SRLI
      else pure (.Illegal_Instruction ())
  | .ITYPE (imm, .Regidx src, .Regidx dst, .ORI) =>
      if imm = 64 ∧ src = 13 ∧ dst = 13 then execute_ITYPE 64 (r 13) (r 13) .ORI
      else pure (.Illegal_Instruction ())
  | .STORE (imm, .Regidx src, .Regidx dst, width) =>
      if imm = 0 ∧ src = 13 ∧ dst = 11 ∧ width = 1 then execute_STORE 0 (r 13) (r 11) 1
      else if imm = 1 ∧ src = 12 ∧ dst = 11 ∧ width = 1 then execute_STORE 1 (r 12) (r 11) 1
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

/-- Explicit successive retirement states of the seven-instruction helper. -/
def afterLoad (s : Machine) (pc value : BitVec 64) : Machine :=
  put (put (put s .nextPC (pc + 2)) .x12 value) .PC (pc + 2)

def afterShift8 (s : Machine) (pc value : BitVec 64) : Machine :=
  put (put (put (afterLoad s pc value) .nextPC (pc + 6)) .x13 (value >>> 8)) .PC (pc + 6)

def afterOri (s : Machine) (pc value : BitVec 64) : Machine :=
  put (put (put (afterShift8 s pc value) .nextPC (pc + 10)) .x13 ((value >>> 8) ||| 64#64)) .PC (pc + 10)

def afterStore0 (s : Machine) (pc value physical0 : BitVec 64) : Machine :=
  put (Quic.RISCV64.LinuxRAM.patchRAM (put (afterOri s pc value) .nextPC (pc + 14))
    physical0 (((value >>> 8).truncate 8) ||| 64#8)) .PC (pc + 14)

def afterStore1 (s : Machine) (pc value physical0 physical1 : BitVec 64) : Machine :=
  put (Quic.RISCV64.LinuxRAM.patchRAM (put (afterStore0 s pc value physical0) .nextPC (pc + 18))
    physical1 (value.truncate 8)) .PC (pc + 18)

def afterZero (s : Machine) (pc value physical0 physical1 : BitVec 64) : Machine :=
  put (put (put (afterStore1 s pc value physical0 physical1) .nextPC (pc + 20)) .x10 0) .PC (pc + 20)

def afterReturn (s : Machine) (pc value physical0 physical1 target : BitVec 64) : Machine :=
  put (put (put (afterZero s pc value physical0 physical1) .nextPC (pc + 22)) .nextPC target) .PC target

end Quic.Vput2.RISCV64
