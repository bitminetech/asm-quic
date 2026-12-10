import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RecordAt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

private def expanded (reg : BitVec 3) : regidx := r (8 + reg.zeroExtend 5)

def bytes : List UInt8 :=
  [0x93, 0x06, 0xf5, 0x7f, 0x03, 0xb7, 0x16, 0x0a, 0x9c, 0x61, 0x3e, 0x97,
   0x83, 0xb7, 0x96, 0x09, 0x33, 0x38, 0xf7, 0x00, 0x7d, 0x18, 0xb3, 0xf7,
   0x07, 0x01, 0x1d, 0x8f, 0x1e, 0x07, 0x83, 0xb7, 0x16, 0x09, 0x3e, 0x97,
   0x18, 0xe2, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 8, 10, 12, 16, 20, 22, 26, 28, 30, 34, 36, 38, 40]

/-- Dispatch the instructions reached by the linked leaf, expanding the
    compressed encodings to their corresponding Sail operations. -/
def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .LOAD (imm, src, dst, false, 8) => execute_LOAD imm src dst false 8
  | .C_LD (0, .Cregidx src, .Cregidx dst) => execute_LOAD 0 (expanded src) (expanded dst) false 8
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .RTYPE (src, first, dst, .SLTU) => execute_RTYPE src first dst .SLTU
  | .C_ADDI (imm, dst) => execute_ITYPE (imm.signExtend 12) dst dst .ADDI
  | .RTYPE (src, first, dst, .AND) => execute_RTYPE src first dst .AND
  | .C_SUB (.Cregidx dst, .Cregidx src) =>
      execute_RTYPE (expanded src) (expanded dst) (expanded dst) .SUB
  | .C_SLLI (imm, dst) => execute_SHIFTIOP imm dst dst .SLLI
  | .C_SD (0, .Cregidx dst, .Cregidx src) => execute_STORE 0 (expanded src) (expanded dst) 8
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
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
  indexPtr : Address
  output : Address
  ringBase : Address
  head : Address
  capacity : Address
  index : Address
  physical : Address
  target : Address

def sum (p : CallState) : Address := p.head + p.index
def below (p : CallState) : Address := if (sum p).toNat < p.capacity.toNat then 1 else 0
def slot (p : CallState) : Address := sum p - (p.capacity &&& (below p - 1))
def value (p : CallState) : Address := p.ringBase + (slot p <<< (7 : Nat))

def call1 (p : CallState) := advance p.entry (p.pc + 4) .x13 (p.input + 2047)
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x14 p.head
def call3 (p : CallState) := advance (call2 p) (p.pc + 10) .x15 p.index
def call4 (p : CallState) := advance (call3 p) (p.pc + 12) .x14 (sum p)
def call5 (p : CallState) := advance (call4 p) (p.pc + 16) .x15 p.capacity
def call6 (p : CallState) := advance (call5 p) (p.pc + 20) .x16 (below p)
def call7 (p : CallState) := advance (call6 p) (p.pc + 22) .x16 (below p - 1)
def call8 (p : CallState) := advance (call7 p) (p.pc + 26) .x15 (p.capacity &&& (below p - 1))
def call9 (p : CallState) := advance (call8 p) (p.pc + 28) .x14 (slot p)
def call10 (p : CallState) := advance (call9 p) (p.pc + 30) .x14 (slot p <<< (7 : Nat))
def call11 (p : CallState) := advance (call10 p) (p.pc + 34) .x15 p.ringBase
def call12 (p : CallState) := advance (call11 p) (p.pc + 36) .x14 (value p)
def call13 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call12 p) .nextPC (p.pc + 38)) p.physical (value p)) .PC (p.pc + 38)
def call14 (p : CallState) := advance (call13 p) (p.pc + 40) .x10 0
def call15 (p : CallState) := put (put (put (call14 p) .nextPC (p.pc + 42))
  .nextPC p.target) .PC p.target

def observedPC (steps : Nat) (s : RAMMachine) : Option Address :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? .PC
  | _ => none

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def observedPCs (p : CallState) : List (Option Address) :=
  offsets.zipIdx |>.map (fun (_, i) => observedPC i p.entry)

def observedAddresses (p : CallState) : List (Option Address) :=
  [(observedReg 1 p.entry .x13).map (· + 161),
   observedReg 2 p.entry .x11,
   (observedReg 4 p.entry .x13).map (· + 153),
   (observedReg 10 p.entry .x13).map (· + 145),
   observedReg 12 p.entry .x12]

end Quic.RecordAt.RISCV64
