import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Data

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def branchCond (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem executeBranch (s : RAMMachine) (pc : Baseline.Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Baseline.Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s)
    (right : (rX_bits rs2).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : bop) (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      .ok (.Retire_Success ()) (if branchCond lhs rhs op then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  rcases supported with rfl | rfl | rfl | rfl
  all_goals
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt, branchCond]
    split <;> rename_i h <;>
      simp [h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]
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





theorem putPut (s : RAMMachine) (r : Register) (a b : RegisterType r) :
    put (put s r a) r b = put s r b := by
  have h : (s.regs.insert r a).insert r b = s.regs.insert r b := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases eq : k = r
    · subst k; simp
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm eq]
  simp only [put, h]

def jump (b : Baseline.Address) (m : RAMMachine) (i : Nat) : RAMMachine :=
  retired (put m .nextPC (address b i)) (address b i)

theorem branchStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (i j n : Nat)
    (site : i ∈ sites) (even : i % 2 = 0) (targetEven : j % 2 = 0)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (imm : BitVec 13) (offset : address l.actualEntry i + sign_extend (m := 64) imm =
      address l.actualEntry j)
    (op : bop) (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (left right : regidx) (a b : Baseline.Address)
    (dec : decodedAt i = (n, .BTYPE (imm,right,left,op)))
    (ha : (rX_bits left).run (staged l.actualEntry m i n) =
      .ok a (staged l.actualEntry m i n))
    (hb : (rX_bits right).run (staged l.actualEntry m i n) =
      .ok b (staged l.actualEntry m i n)) :
    Executes [plain l.actualEntry i n] m
      (jump l.actualEntry m (if branchCond a b op then j else i+n)) := by
  let q := staged l.actualEntry m i n
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fr
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [offset]
    exact pc_even e j targetEven
  have act := executeBranch q (address l.actualEntry i) imm left right a b
    (read_staged pc (by decide)) ha hb aligned (zca_of_frame fq.protectedFrame e.misa) op which
  rw [offset] at act
  have obs : (observed (fetchWidth i n) (.BTYPE (imm,right,left,op))).run m =
      .ok (plain l.actualEntry i n) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp [observed, run_bind, run_map, readPC, run_pure, plain]
  by_cases taken : branchCond a b op = true
  · simp only [taken, if_true] at act ⊢
    have run := step_one e fr i n site even pc _ dec _ _ rfl obs act (read_put _ _ _)
    simpa only [jump, q, staged, putPut] using run
  · simp only [taken, if_false] at act ⊢
    exact step_one e fr i n site even pc _ dec _ _ rfl obs act (read_put _ _ _)

theorem direct_jump (s : RAMMachine) (pc next : Baseline.Address) (displacement : BitVec 21)
    (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) displacement) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL displacement (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) displacement)) := by
  rw [execute_JAL]
  simp only [get_next_pc, run_bind, run_read s .PC pc atPC, run_read s .nextPC next atNext,
    permit_jump s _ aligned compressed]
  rfl

theorem jumpStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (i j n : Nat)
    (site : i ∈ sites) (even : i % 2 = 0) (targetEven : j % 2 = 0)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (imm : BitVec 21) (offset : address l.actualEntry i + sign_extend (m := 64) imm =
      address l.actualEntry j)
    (dec : decodedAt i = (n, .JAL (imm,r 0))) :
    Executes [plain l.actualEntry i n] m (jump l.actualEntry m j) := by
  let q := staged l.actualEntry m i n
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fr
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [offset]
    exact pc_even e j targetEven
  have act := direct_jump q (address l.actualEntry i) (address l.actualEntry (i+n)) imm
    (read_staged pc (by decide)) (read_put _ _ _) aligned (zca_of_frame fq.protectedFrame e.misa)
  rw [offset] at act
  have obs : (observed (fetchWidth i n) (.JAL (imm,r 0))).run m =
      .ok (plain l.actualEntry i n) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp [observed, run_bind, run_map, readPC, run_pure, plain]
  have run := step_one e fr i n site even pc _ dec _ _ rfl obs act (read_put _ _ _)
  simpa only [jump, q, staged, putPut] using run

theorem retStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (pc : m.regs.get? .PC = some (address l.actualEntry 86)) :
    let q := staged l.actualEntry m 86 2
    Executes [plain l.actualEntry 86 2] m
      (retired (put q .nextPC (returnPC l)) (returnPC l)) := by
  intro q
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fr
  have link : q.regs.get? .x1 = some (returnPC l) :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans e.atLink
  have exec := run_link_return q _ _ link (read_put _ _ _) (lowbit _ e.returnAligned)
    (zca_of_frame fq.protectedFrame e.misa)
    (landing_disabled_of_frame fq.protectedFrame e.misa e.supervisor e.machineConfig e.mode)
  apply step_one e fr 86 2 (by decide) (by decide) pc (.JALR (0,r 1,r 0)) rfl _ _ rfl _ exec
    (read_put _ _ _)
  have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry 86) m := run_read _ _ _ pc
  simp [observed, run_bind, run_map, readPC, run_pure, plain]

theorem read1 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read5 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read6 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read7 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read10 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read11 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read12 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read13 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read14 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read15 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read16 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x16 = some v) :
    (rX_bits (r 16)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read17 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read0 (m : RAMMachine) : (rX_bits (r 0)).run m = .ok 0 m := rfl

theorem jumpFrame {s : Guest} {m : RAMMachine} {base : Baseline.Address}
    (fr : ResidentFrame s.footprint s.machine m) (i : Nat) :
    ResidentFrame s.footprint s.machine (jump base m i) :=
  resident_trans (resident_trans fr (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem branchTarget (base : Baseline.Address) (i j : Nat) (delta : BitVec 13)
    (sum : BitVec.ofNat 64 i + sign_extend (m := 64) delta = BitVec.ofNat 64 j) :
    address base i + sign_extend (m := 64) delta = address base j := by
  simp only [address, BitVec.add_assoc, sum]

end Quic.AssignIDs.RISCV64
