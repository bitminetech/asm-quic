import Expected.QuicIdleResetRISCV64Threshold

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

def branchResult (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

def BranchExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s →
    ∀ j word imm rs1 rs2 op lhs rhs,
    words[j]? = some (word,.BTYPE (imm,rs2,rs1,op)) →
    (op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) →
    s.regs.get? .PC = some (address c.base (4 * j)) →
    Sail.BitVec.access (address c.base (4 * j) + imm.signExtend 64) 0 = 0#1 →
    (rX_bits rs1).run (put s .nextPC (address c.base (4 * j + 4))) =
      .ok lhs (put s .nextPC (address c.base (4 * j + 4))) →
    (rX_bits rs2).run (put s .nextPC (address c.base (4 * j + 4))) =
      .ok rhs (put s .nextPC (address c.base (4 * j + 4))) →
    let dest := if branchResult lhs rhs op then address c.base (4 * j) + imm.signExtend 64
                else address c.base (4 * j + 4)
    let t := put (put s .nextPC dest) .PC dest
    Fetched s [(address c.base (4 * j),none,none)] t ∧ Frame c t

end Quic.IdleReset.RISCV64
