import Models.QuicPTOPeriodUncappedRISCV64Invalid
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def allOffsets : List Nat :=
  [0, 2, 4, 8, 12, 16, 20, 22, 24, 28, 32, 34, 38, 42, 46, 48, 52, 56,
   60, 64, 66, 70, 74, 78, 82, 86, 90, 92, 94, 96, 98]

private abbrev r : BitVec 5 → regidx := .Regidx
private def expanded (rs : BitVec 3) : regidx := r (rs.zeroExtend 5 + 8)

def executeFull : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, rd, .ADDI) => execute_ITYPE imm rs rd .ADDI
  | .LOAD (imm, rs, rd, false, 8) => execute_LOAD imm rs rd false 8
  | .BTYPE (imm, rs2, rs1, kind) => execute_BTYPE imm rs2 rs1 kind
  | .SHIFTIOP (imm, rs, rd, kind) => execute_SHIFTIOP imm rs rd kind
  | .RTYPE (rs2, rs1, rd, kind) => execute_RTYPE rs2 rs1 rd kind
  | .C_BNEZ (imm, .Cregidx rs) => execute_BTYPE ((imm ++ 0#1).signExtend 13) (r 0) (expanded rs) .BNE
  | .C_SLLI (imm, rs) => execute_SHIFTIOP imm rs rs .SLLI
  | .C_MV (rd, rs) => execute_RTYPE rs (r 0) rd .ADD
  | .C_SD (imm, .Cregidx data, .Cregidx addr) =>
      execute_STORE (imm.zeroExtend 12 <<< 3) (expanded addr) (expanded data) 8
  | inst => executeSite inst

structure FullContext extends Context where
  allAligned : ∀ i ∈ allOffsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  allScope : ∀ i ∈ allOffsets,
    scope (relativeAddress p.base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i + 2) 2 (.InstructionFetch ())
  allCode : ∀ i ∈ allOffsets, InitialFetchGranules map p.entry (relativeAddress p.base i)
    (halfword i) (highHalf map p.base i)
  connScope : ∀ offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset],
    scope (p.conn + offset) 8 (.Load .Data)
  connReadable : ∀ offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset],
    OrdinaryRead map p.entry (p.conn + offset) 8 (.Load .Data)
  connUnmasked : ∀ offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset],
    (transform_effective_address (.Virtaddr (p.conn + offset)) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (p.conn + offset)) p.entry

def observeFull (base : Word) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 12 => pure (pc, some ((← s.regs.get? .x15) + 233, 8), none)
  | 34 => pure (pc, some ((← s.regs.get? .x15) + 225, 8), none)
  | 52 => pure (pc, some ((← s.regs.get? .x15) + 49, 8), none)
  | 66 => pure (pc, some ((← s.regs.get? .x15) + 249, 8), none)
  | 90 => pure (pc, none, some (← s.regs.get? .x12, 8))
  | _ => pure (pc, none, none)

inductive FetchedFull (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : FetchedFull base s [] s
  | next {s t u : RAMMachine} {head : Event} {trace : List Event}
      (observation : observeFull base s = some head)
      (step : (retireFetched executeFull).run s = .ok true t)
      (tail : FetchedFull base t trace u) : FetchedFull base s (head :: trace) u

def Preserved (reg : Register) : Prop :=
  reg ≠ .PC ∧ reg ≠ .nextPC ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧
    reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16

def FullReturn (c : FullContext) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some (result (inputs c.toContext)).1 ∧
  ∀ reg, Preserved reg → t.regs.get? reg = c.p.entry.regs.get? reg

end Quic.PTOPeriodUncapped.RISCV64
