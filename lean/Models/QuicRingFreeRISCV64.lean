import Models.RISCV64WordRAM
import Reference.QuicRingFree

noncomputable section
namespace Quic.RingFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def bytes : List UInt8 :=
  [0x13, 0x06, 0xf5, 0x7f, 0x83, 0x36, 0x96, 0x0a, 0x03, 0x37, 0x96, 0x09,
   0xb3, 0xb6, 0xe6, 0x00, 0x94, 0xe1, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 8, 12, 16, 18, 20]

/-- Restricted dispatcher for the seven decoded sites. -/
def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, .Regidx src, .Regidx dst, .ADDI) =>
      if imm = 2047 ∧ src = 10 ∧ dst = 12 then execute_ITYPE 2047 (r 10) (r 12) .ADDI
      else pure (.Illegal_Instruction ())
  | .LOAD (imm, .Regidx src, .Regidx dst, u, width) =>
      if imm = 169 ∧ src = 12 ∧ dst = 13 ∧ u = false ∧ width = 8 then
        execute_LOAD 169 (r 12) (r 13) false 8
      else if imm = 153 ∧ src = 12 ∧ dst = 14 ∧ u = false ∧ width = 8 then
        execute_LOAD 153 (r 12) (r 14) false 8
      else pure (.Illegal_Instruction ())
  | .RTYPE (.Regidx src, .Regidx first, .Regidx dst, .SLTU) =>
      if src = 14 ∧ first = 13 ∧ dst = 13 then execute_RTYPE (r 14) (r 13) (r 13) .SLTU
      else pure (.Illegal_Instruction ())
  | .C_SD (imm, .Cregidx dst, .Cregidx src) =>
      if imm = 0 ∧ dst = 3 ∧ src = 5 then execute_STORE 0 (r 13) (r 11) 8
      else pure (.Illegal_Instruction ())
  | .C_LI (imm, .Regidx dst) =>
      if imm = 0 ∧ dst = 10 then execute_ITYPE 0 (r 0) (r 10) .ADDI
      else pure (.Illegal_Instruction ())
  | .C_JR (.Regidx src) =>
      if src = 1 then execute_JALR 0 (r 1) (r 0)
      else pure (.Illegal_Instruction ())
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
  count : Address
  capacity : Address
  physical : Address
  target : Address

def value (p : CallState) : Address := if p.count.toNat < p.capacity.toNat then 1 else 0
def call1 (p : CallState) := advance p.entry (p.pc + 4) .x12 (p.input + 2047)
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x13 p.count
def call3 (p : CallState) := advance (call2 p) (p.pc + 12) .x14 p.capacity
def call4 (p : CallState) := advance (call3 p) (p.pc + 16) .x13 (value p)
def call5 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call4 p) .nextPC (p.pc + 18)) p.physical (value p)) .PC (p.pc + 18)
def call6 (p : CallState) := advance (call5 p) (p.pc + 20) .x10 0
def call7 (p : CallState) := put (put (put (call6 p) .nextPC (p.pc + 22))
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
  [(observedReg 1 p.entry .x12).map (· + 169),
   (observedReg 2 p.entry .x12).map (· + 153),
   observedReg 4 p.entry .x11]

end Quic.RingFree.RISCV64
