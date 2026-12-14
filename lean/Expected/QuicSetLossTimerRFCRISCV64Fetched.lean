import Expected.QuicSetLossTimerRFCRISCV64Decode

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Event Word)

/-- Compressed instructions are expanded before architectural execution.
The existing timer executor handles the remaining scalar instructions. -/
def execute (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .MUL (rs2, rs1, rd, op) => execute_MUL rs2 rs1 rd op
  | .RTYPE (rs2, rs1, rd, .SLTU) => execute_RTYPE rs2 rs1 rd .SLTU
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
  | 140 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 150 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 156 => return (pc, some ((← s.regs.get? .x20) + 488, 8), none)
  | 170 => return (pc, some ((← s.regs.get? .x9) + 72, 8), none)
  | 186 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 198 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 204 => return (pc, some ((← s.regs.get? .x20) + 64, 8), none)
  | 250 => return (pc, some ((← s.regs.get? .x9) + 16, 8), none)
  | 258 => return (pc, some ((← s.regs.get? .x9) + 72, 8), none)
  | 284 => return (pc, none, some ((← s.regs.get? .x2) + 48, 8))
  | 296 => return (pc, some ((← s.regs.get? .x2) + 56, 8), none)
  | 302 => return (pc, some ((← s.regs.get? .x2) + 40, 8), none)
  | 304 => return (pc, some (← s.regs.get? .x5, 8), none)
  | 328 => return (pc, none, some ((← s.regs.get? .x31) + 257, 8))
  | 334 => return (pc, some (← s.regs.get? .x2, 8), none)
  | 336 => return (pc, some ((← s.regs.get? .x2) + 8, 8), none)
  | 338 => return (pc, some ((← s.regs.get? .x2) + 16, 8), none)
  | 340 => return (pc, some ((← s.regs.get? .x2) + 24, 8), none)
  | 342 => return (pc, some ((← s.regs.get? .x2) + 32, 8), none)
  | 70 => return (pc, some ((← s.regs.get? .x9) + 16, 8), none)
  | 78 => return (pc, some ((← s.regs.get? .x9) + 72, 8), none)
  | 94 => return (pc, some ((← s.regs.get? .x31) + 305, 8), none)
  | 112 => return (pc, some ((← s.regs.get? .x31) + 313, 8), none)
  | 242 => return (pc, some ((← s.regs.get? .x20) + 488, 8), none)
  | 270 => return (pc, some ((← s.regs.get? .x9) + 856, 8), none)
  | off => if off ∈ offsets then some (pc, none, none) else none

def temporary : List Register :=
  [.PC, .nextPC, .x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
    .x18, .x19, .x20, .x28, .x29, .x30, .x31]

def Unchanged (s t : RAMMachine) : Prop :=
  ∀ r ∉ temporary, t.regs.get? r = s.regs.get? r

theorem Unchanged.refl (s : RAMMachine) : Unchanged s s := fun _ _ => rfl

theorem Unchanged.trans (h : Unchanged s t) (k : Unchanged t u) : Unchanged s u :=
  fun r hr => (k r hr).trans (h r hr)

inductive Fetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {event : Event} {trace : List Event}
      (observation : observe base s = some event)
      (step : (retireFetched execute).run s = .ok true t)
      (other : Unchanged s t)
      (tail : Fetched base t trace u) : Fetched base s (event :: trace) u

end Quic.SetLossTimer.RFC9002.RISCV64
