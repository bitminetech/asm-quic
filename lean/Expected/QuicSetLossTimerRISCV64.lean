import Expected.QuicSetLossTimerRISCV64Artifact
import Expected.QuicCloseTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Event Word)

def bytes : List UInt8 := Artifact.image

def offsets : List Nat := Linked.retireOffsets .linuxRV

def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec

def instructionWidth (off : Nat) : Nat :=
  if (halfword off &&& 3) = 3 then 4 else 2

/-- Compressed instructions are expanded before architectural execution.
The existing timer executor handles the remaining scalar instructions. -/
def execute (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .ITYPE (imm, rs, rd, .ANDI) => execute_ITYPE imm rs rd .ANDI
  | .C_ADDI (imm, rd) =>
      match execute_C_ADDI imm rd with
      | .ExecuteAs x => Quic.CloseTimer.RISCV64.execute x
      | x => pure x
  | .C_J imm =>
      match execute_C_J imm with
      | .ExecuteAs x => Quic.CloseTimer.RISCV64.execute x
      | x => pure x
  | x => Quic.CloseTimer.RISCV64.execute x

/-- Record the retired instruction address and any explicit word access.
Addresses use the pre-state architectural register values. -/
def observe (base : Word) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  match ((pc : Word) - base).toNat with
  | 2 => return (pc, none, some (← s.regs.get? .x2, 8))
  | 4 => return (pc, none, some ((← s.regs.get? .x2) + 8, 8))
  | 6 => return (pc, none, some ((← s.regs.get? .x2) + 16, 8))
  | 8 => return (pc, none, some ((← s.regs.get? .x2) + 24, 8))
  | 10 => return (pc, none, some ((← s.regs.get? .x2) + 32, 8))
  | 14 => return (pc, none, some ((← s.regs.get? .x2) + 40, 8))
  | 22 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 32 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 36 => return (pc, some ((← s.regs.get? .x10) + 56, 8), none)
  | 60 => return (pc, some ((← s.regs.get? .x9) + 8, 8), none)
  | 74 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 84 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 90 => return (pc, some ((← s.regs.get? .x20) + 488, 8), none)
  | 104 => return (pc, some ((← s.regs.get? .x9) + 72, 8), none)
  | 120 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 132 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 138 => return (pc, some ((← s.regs.get? .x20) + 64, 8), none)
  | 176 => return (pc, some ((← s.regs.get? .x9) + 16, 8), none)
  | 184 => return (pc, some ((← s.regs.get? .x9) + 72, 8), none)
  | 200 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 212 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 218 => return (pc, some ((← s.regs.get? .x2) + 40, 8), none)
  | 220 => return (pc, some (← s.regs.get? .x5, 8), none)
  | 244 => return (pc, none, some ((← s.regs.get? .x31) + 257, 8))
  | 250 => return (pc, some (← s.regs.get? .x2, 8), none)
  | 252 => return (pc, some ((← s.regs.get? .x2) + 8, 8), none)
  | 254 => return (pc, some ((← s.regs.get? .x2) + 16, 8), none)
  | 256 => return (pc, some ((← s.regs.get? .x2) + 24, 8), none)
  | 258 => return (pc, some ((← s.regs.get? .x2) + 32, 8), none)
  | off => if off ∈ offsets then some (pc, none, none) else none

inductive Fetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {event : Event} {trace : List Event}
      (observation : observe base s = some event)
      (step : (retireFetched execute).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (event :: trace) u

def InstructionWidthsExpected : Prop :=
  (offsets.zip (offsets.drop 1 ++ [bytes.length])).all
    (fun (offset, next) => offset + instructionWidth offset == next) = true

end Quic.SetLossTimer.RISCV64
