import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def words : List (BitVec 32) :=
  [0x00053683, 0xfe868693, 0x01053703, 0x40e686b3, 0x0005b703, 0x00e6b7b3,
   0x40e686b3, 0xfff78793, 0x00f6f6b3, 0x00d63023, 0x00000513, 0x00008067]

def byteImage : List UInt8 :=
  words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i =>
    UInt8.ofBitVec (w.extractLsb' (8 * i) 8)

def offsets : List Nat := (List.range 12).map (4 * ·)

def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .LOAD (imm, src, dst, false, 8) => execute_LOAD imm src dst false 8
  | .RTYPE (rs2, rs1, dst, .SLTU) => execute_RTYPE rs2 rs1 dst .SLTU
  | .RTYPE (rs2, rs1, dst, .SUB) => execute_RTYPE rs2 rs1 dst .SUB
  | .RTYPE (rs2, rs1, dst, .AND) => execute_RTYPE rs2 rs1 dst .AND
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
  actions : Address
  reserveInput : Address
  output : Address
  size : Address
  count : Address
  reserve : Address
  physical : Address
  target : Address

def remaining (p : CallState) : Address := p.size - 24#64 - p.count
def underflow (p : CallState) : Address := if (remaining p).toNat < p.reserve.toNat then 1 else 0
def value (p : CallState) : Address :=
  (remaining p - p.reserve) &&& (underflow p + 0xffffffffffffffff#64)

def call1 (p : CallState) := advance p.entry (p.pc + 4) .x13 p.size
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x13 (p.size - 24#64)
def call3 (p : CallState) := advance (call2 p) (p.pc + 12) .x14 p.count
def call4 (p : CallState) := advance (call3 p) (p.pc + 16) .x13 (remaining p)
def call5 (p : CallState) := advance (call4 p) (p.pc + 20) .x14 p.reserve
def call6 (p : CallState) := advance (call5 p) (p.pc + 24) .x15 (underflow p)
def call7 (p : CallState) := advance (call6 p) (p.pc + 28) .x13 (remaining p - p.reserve)
def call8 (p : CallState) := advance (call7 p) (p.pc + 32) .x15 (underflow p + 0xffffffffffffffff#64)
def call9 (p : CallState) := advance (call8 p) (p.pc + 36) .x13 (value p)
def call10 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call9 p) .nextPC (p.pc + 40)) p.physical (value p)) .PC (p.pc + 40)
def call11 (p : CallState) := advance (call10 p) (p.pc + 44) .x10 0
def call12 (p : CallState) := put (put (put (call11 p) .nextPC (p.pc + 48))
  .nextPC p.target) .PC p.target

def observedPC (steps : Nat) (s : RAMMachine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

end Quic.Room.RISCV64
