import Models.RISCV64WordRAM
import Reference.QuicStreamResetAcked

noncomputable section
namespace Quic.StreamResetAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def bytes : List UInt8 :=
  [0x83, 0x32, 0x05, 0x00, 0x93, 0xe2, 0x02, 0x04,
   0x23, 0x30, 0x55, 0x00, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 8, 12, 14]

/-- Only the exact decoded instructions used by this leaf are admitted. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, .Regidx src, .Regidx dst, u, width) =>
      if imm = 0 ∧ src = 10 ∧ dst = 5 ∧ u = false ∧ width = 8 then
        execute_LOAD 0 (r 10) (r 5) false 8
      else pure (.Illegal_Instruction ())
  | .ITYPE (imm, .Regidx src, .Regidx dst, .ORI) =>
      if imm = 64 ∧ src = 5 ∧ dst = 5 then execute_ITYPE 64 (r 5) (r 5) .ORI
      else pure (.Illegal_Instruction ())
  | .STORE (imm, .Regidx src, .Regidx dst, width) =>
      if imm = 0 ∧ src = 5 ∧ dst = 10 ∧ width = 8 then execute_STORE 0 (r 5) (r 10) 8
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
  flags : Address
  prior : Address
  physical : Address
  target : Address

def value (p : CallState) : Address := p.prior ||| 64
def call1 (p : CallState) := advance p.entry (p.pc + 4) .x5 p.prior
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x5 (value p)
def call3 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call2 p) .nextPC (p.pc + 12)) p.physical (value p)) .PC (p.pc + 12)
def call4 (p : CallState) := advance (call3 p) (p.pc + 14) .x10 0
def call5 (p : CallState) := put (put (put (call4 p) .nextPC (p.pc + 16))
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
  [observedReg 0 p.entry .x10, observedReg 2 p.entry .x10]

end Quic.StreamResetAcked.RISCV64
