import Expected.QuicRangesRemoveRISCV64Scalar
import Proofs.QuicRangesRemoveRISCV64Read

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem scalarSites_image (off : Nat) (h : off ∈ scalarSites) : off ∈ sites := by
  simp only [scalarSites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BLTU).run s =
      .ok (.Retire_Success ()) (if lhs.toNat < rhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

private theorem branchGE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BGEU).run s =
      .ok (.Retire_Success ()) (if rhs.toNat ≤ lhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : rhs.toNat ≤ lhs.toNat <;>
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem align_lowbit (x : Address) :
    Sail.BitVec.access x 0 = 0#1 ↔ x.toNat % 2 = 0 := by
  change BitVec.ofBool (x.getLsbD 0) = 0#1 ↔ _
  simp [BitVec.getLsbD, Nat.testBit_zero]
  by_cases h : x.toNat % 2 = 1 <;> simp [h] <;> omega

theorem align_delta (pc d : Address) (a : Sail.BitVec.access pc 0 = 0#1)
    (b : Sail.BitVec.access d 0 = 0#1) : Sail.BitVec.access (pc+d) 0 = 0#1 := by
  rw [align_lowbit] at a b ⊢
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, a, b]

set_option linter.unusedSimpArgs false in
theorem scalar : ScalarExpected := by
  intro mapping m p pc off site atPC aligned compressed landing grant width s regs compressedStage landingStage alignNext
  have decoded := fetch_decode mapping m pc off (scalarSites_image off site) atPC aligned compressed landing grant
  simp only [scalarSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have pcStage : s.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans atPC
    have nextStage : s.regs.get? .nextPC = some (pc + BitVec.ofNat 64 width) := read_put _ _ _
    have read0 : (rX_bits (r 0)).run s = .ok 0 s := rfl
    have read10 : (rX_bits (r 10)).run s = .ok p.space s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.space]
    have read12 : (rX_bits (r 12)).run s = .ok p.cursor s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.cursor]
    have read14 : (rX_bits (r 14)).run s = .ok p.count s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.count]
    have read15 : (rX_bits (r 15)).run s = .ok p.first s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.first]
    have read16 : (rX_bits (r 16)).run s = .ok p.next s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.next]
    have read17 : (rX_bits (r 17)).run s = .ok p.source s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.source]
    have read13 : (rX_bits (r 13)).run s = .ok p.cap s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regs.cap]
    refine retire_of_fetchDecode _ _ _ _ _ _ atPC decoded ?_ ?_
    case refine_2 =>
      simp only [scalarAfter, scalarNext]
      first
      | exact read_put _ _ _
      | exact (read_put_other _ _ _ _ (by decide)).trans nextStage
      | split <;> first | exact read_put _ _ _ | exact nextStage
  · exact branchLT s pc 56 _ _ _ _ pcStage read13 read14 (align_delta pc 56 aligned (by decide)) compressedStage
  · exact branchGE s pc 52 _ _ _ _ pcStage read12 read14 (align_delta pc 52 aligned (by decide)) compressedStage
  · change (execute_ITYPE 8 (r 10) (r 15) .ADDI).run s = _
    simp only [execute_ITYPE, run_bind, read10, run_pure]
    rfl
  · change (execute_ITYPE 1 (r 12) (r 16) .ADDI).run s = _
    simp only [execute_ITYPE, run_bind, read12, run_pure]
    rfl
  · exact branchGE s pc 30 _ _ _ _ pcStage read16 read14 (align_delta pc 30 aligned (by decide)) compressedStage
  · change (execute_SHIFTIOP 4 (r 16) (r 17) .SLLI).run s = _
    simp only [execute_SHIFTIOP, run_bind, read16, run_pure]
    rfl
  · change (execute_RTYPE (r 15) (r 17) (r 17) .ADD).run s = _
    simp only [execute_RTYPE, run_bind, read17, read15, run_pure]
    rfl
  · change (execute_RTYPE (r 16) (r 0) (r 12) .ADD).run s = _
    simp only [execute_RTYPE, run_bind, read0, read16, run_pure, BitVec.zero_add]
    erw [show (0 : Address) + p.next = p.next from BitVec.zero_add _]
    rfl
  · have jump := permit_jump s (pc-32) alignNext compressedStage
    have addr : pc + sign_extend (m := 64) (-32 : BitVec 21) = pc - 32 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    have zeroWrite (q : RAMMachine) : (wX_bits (r 0) (pc+2)).run q = .ok () q := rfl
    have nr : (get_next_pc ()).run s = .ok (pc+2) s := run_read _ .nextPC _ nextStage
    change (execute_JAL (-32) (r 0)).run s = _
    simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ pcStage,
      nr, addr, jump, zeroWrite]
    rfl
  · change (execute_ITYPE (-1) (r 14) (r 14) .ADDI).run s = _
    simp only [execute_ITYPE, run_bind, read14, run_pure]
    simp only [scalarAfter, BitVec.sub_eq_add_neg]
    rfl
  · change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s = _
    simp only [execute_ITYPE, run_bind, read0, run_pure]
    rfl
  · exact run_link_return s _ _ regs.link nextStage alignNext compressedStage landingStage
  · change (execute_ITYPE 2 (r 0) (r 10) .ADDI).run s = _
    simp only [execute_ITYPE, run_bind, read0, run_pure]
    rfl
  · exact run_link_return s _ _ regs.link nextStage alignNext compressedStage landingStage

end Quic.RangesRemove.RISCV64
