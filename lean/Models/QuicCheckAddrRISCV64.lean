import Models.RISCV64WordRAM

noncomputable section
namespace Quic.CheckAddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def words : List (BitVec 32) :=
  [0x00053603, 0xffd67613, 0x00464613, 0x00853683, 0x0106d693,
   0x00d66633, 0x00163613, 0x00c5b023, 0x00000513, 0x00008067]

def byteImage : List UInt8 :=
  words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i =>
    UInt8.ofBitVec (w.extractLsb' (8 * i) 8)

def offsets : List Nat := (List.range 10).map (4 * ·)

def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .ITYPE (imm, src, dst, .ANDI) => execute_ITYPE imm src dst .ANDI
  | .ITYPE (imm, src, dst, .XORI) => execute_ITYPE imm src dst .XORI
  | .ITYPE (imm, src, dst, .SLTIU) => execute_ITYPE imm src dst .SLTIU
  | .LOAD (imm, src, dst, false, 8) => execute_LOAD imm src dst false 8
  | .SHIFTIOP (imm, src, dst, .SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .RTYPE (rs2, rs1, dst, .OR) => execute_RTYPE rs2 rs1 dst .OR
  | .STORE (imm, data, src, 8) => execute_STORE imm data src 8
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def advance (s : RAMMachine) (pc : Address) (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg value) .PC pc

structure CallState where
  entry : RAMMachine
  pc : Address
  input : Address
  output : Address
  family : Address
  port : Address
  physical : Address
  target : Address

def maskedFamily (p : CallState) : Address := p.family &&& 0xfffffffffffffffd
def checkFamily (p : CallState) : Address := maskedFamily p ^^^ 4
def checkPort (p : CallState) : Address := p.port >>> 16
def combined (p : CallState) : Address := checkFamily p ||| checkPort p
def value (p : CallState) : Address := if combined p = 0 then 1 else 0

def call1 (p : CallState) := advance (p.entry) (p.pc + 4) .x12 (p.family)
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x12 (maskedFamily p)
def call3 (p : CallState) := advance (call2 p) (p.pc + 12) .x12 (checkFamily p)
def call4 (p : CallState) := advance (call3 p) (p.pc + 16) .x13 (p.port)
def call5 (p : CallState) := advance (call4 p) (p.pc + 20) .x13 (checkPort p)
def call6 (p : CallState) := advance (call5 p) (p.pc + 24) .x12 (combined p)
def call7 (p : CallState) := advance (call6 p) (p.pc + 28) .x12 (value p)
def call8 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call7 p) .nextPC (p.pc + 32)) p.physical (value p)) .PC (p.pc + 32)
def call9 (p : CallState) := advance (call8 p) (p.pc + 36) .x10 (0)
def call10 (p : CallState) := put (put (put (call9 p) .nextPC (p.pc + 40))
  .nextPC p.target) .PC p.target

def observedPC (steps : Nat) (s : RAMMachine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

end Quic.CheckAddr.RISCV64
