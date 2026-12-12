import Expected.QuicIdleResetRISCV64Branch
import Proofs.QuicIdleResetRISCV64Threshold

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem executeBranch (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s)
    (right : (rX_bits rs2).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : bop) (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      .ok (.Retire_Success ()) (if branchResult lhs rhs op then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  rcases supported with rfl | rfl | rfl | rfl
  all_goals
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt, branchResult]
    split <;> rename_i h <;>
      simp [run_read s .PC pc atPC, jump, RETIRE_SUCCESS]
    all_goals first
      | change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega




theorem branch_equal : BranchExpected := by
  intro c e s frame j word imm rs1 rs2 op lhs rhs catalog supported pc aligned left right
  let fall := address c.base (4 * j + 4)
  let taken := address c.base (4 * j) + imm.signExtend 64
  let z := staged c s j
  have sz : Frame c z := frameReg frame .nextPC fall (by simp [preserved,ScratchRegister])
  have cpu := e.cpu s frame
  have cpuz := e.cpu z sz
  have pcZ : z.regs.get? .PC = some (address c.base (4 * j)) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have obs : observe s (.BTYPE (imm,rs2,rs1,op)) = some (address c.base (4 * j),none,none) := by
    simp [observe,pc]
  have effect := executeBranch z (address c.base (4 * j)) imm rs1 rs2 lhs rhs pcZ left right aligned cpuz.1 op supported
  change (execute (.BTYPE (imm,rs2,rs1,op))).run z =
    .ok (.Retire_Success ()) (if branchResult lhs rhs op then put z .nextPC taken else z) at effect
  by_cases h : branchResult lhs rhs op
  · simp only [if_pos h] at effect ⊢
    have next : (put z .nextPC taken).regs.get? .nextPC = some taken := read_put _ _ _
    have real := fetched_word c.mapping s (put z .nextPC taken) c.base j _ taken _ catalog pc
      (codeEven c e j) (e.fetch s frame j _ catalog) cpu.1 cpu.2 obs effect next
    have redundant : put z .nextPC taken = put s .nextPC taken := by
      simp [z, staged, put]
      apply Std.ExtDHashMap.ext_get?
      intro reg
      by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]
    exact ⟨by rwa [redundant] at real,
      frameReg (frameReg frame .nextPC taken (by simp [preserved,ScratchRegister])) .PC taken
        (by simp [preserved,ScratchRegister])⟩
  · simp only [if_neg h] at effect ⊢
    have next : z.regs.get? .nextPC = some fall := read_put _ _ _
    have real := fetched_word c.mapping s z c.base j _ fall _ catalog pc (codeEven c e j)
      (e.fetch s frame j _ catalog) cpu.1 cpu.2 obs effect next
    exact ⟨real, frameReg sz .PC fall (by simp [preserved,ScratchRegister])⟩

end Quic.IdleReset.RISCV64
