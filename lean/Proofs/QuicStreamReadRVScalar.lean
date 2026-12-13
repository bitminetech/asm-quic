import Proofs.QuicStreamReadRVMemory

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def branchCond (lhs rhs : Baseline.Address) : bop → Bool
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
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i j n : Nat)
    (site : i ∈ offsets) (even : i % 2 = 0) (targetEven : j % 2 = 0)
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
    Executes l.actualEntry [plain l.actualEntry i n] m
      (jump l.actualEntry m (if branchCond a b op then j else i+n)) := by
  let q := staged l.actualEntry m i n
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [offset]
    exact pc_even e j targetEven
  have act := executeBranch q (address l.actualEntry i) imm left right a b
    (read_staged pc (by decide)) ha hb aligned (zca_of_frame fq e.misa) op which
  rw [offset] at act
  have obs : (observed (fetchWidth i n) (.BTYPE (imm,right,left,op))).run m =
      .ok (plain l.actualEntry i n) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp [observed, run_bind, run_map, readPC, run_pure, plain]
  by_cases taken : branchCond a b op = true
  · simp only [taken, if_true] at act ⊢
    have run := step_one e fr i n site even pc _ dec _ _ obs act (read_put _ _ _)
    simpa only [jump, q, staged, putPut] using run
  · simp only [taken, if_false] at act ⊢
    exact step_one e fr i n site even pc _ dec _ _ obs act (read_put _ _ _)

theorem direct_jump (s : RAMMachine) (pc next : Baseline.Address) (displacement : BitVec 21)
    (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) displacement) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL displacement (rvReg 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) displacement)) := by
  rw [execute_JAL]
  simp only [get_next_pc, run_bind, run_read s .PC pc atPC, run_read s .nextPC next atNext,
    permit_jump s _ aligned compressed]
  rfl

theorem jumpStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i j n : Nat)
    (site : i ∈ offsets) (even : i % 2 = 0) (targetEven : j % 2 = 0)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (imm : BitVec 21) (offset : address l.actualEntry i + sign_extend (m := 64) imm =
      address l.actualEntry j)
    (dec : decodedAt i = (n, .JAL (imm,rvReg 0))) :
    Executes l.actualEntry [plain l.actualEntry i n] m (jump l.actualEntry m j) := by
  let q := staged l.actualEntry m i n
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [offset]
    exact pc_even e j targetEven
  have act := direct_jump q (address l.actualEntry i) (address l.actualEntry (i+n)) imm
    (read_staged pc (by decide)) (read_put _ _ _) aligned (zca_of_frame fq e.misa)
  rw [offset] at act
  have obs : (observed (fetchWidth i n) (.JAL (imm,rvReg 0))).run m =
      .ok (plain l.actualEntry i n) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp [observed, run_bind, run_map, readPC, run_pure, plain]
  have run := step_one e fr i n site even pc _ dec _ _ obs act (read_put _ _ _)
  simpa only [jump, q, staged, putPut] using run

theorem retStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) {i : Nat}
    (site : i ∈ offsets) (dec : decodedAt i = (2, .JALR (0,rvReg 1,rvReg 0)))
    (pc : m.regs.get? .PC = some (address l.actualEntry i)) :
    Executes l.actualEntry [plain l.actualEntry i 2] m
      (retired (put m .nextPC (continuation l)) (continuation l)) := by
  let q := staged l.actualEntry m i 2
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  have link : q.regs.get? .x1 = some (continuation l) :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans e.link
  have exec := run_link_return q _ _ link (read_put _ _ _) (lowbit _ e.returnAligned)
    (zca_of_frame fq e.misa)
    (landing_disabled_of_frame fq e.misa e.senvcfg e.menvcfg e.user)
  have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
  have obs : (observed (fetchWidth i 2) (.JALR (0,rvReg 1,rvReg 0))).run m =
      .ok (plain l.actualEntry i 2) m := by
    simp [observed, run_bind, run_map, readPC, run_pure, plain]
  have w := step_one e fr i 2 site (codeEven _ site) pc _ dec _ _ obs exec (read_put _ _ _)
  simpa only [q, staged, putPut] using w

theorem read1 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x1 = some v) :
    (rX_bits (rvReg 1)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read5 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x5 = some v) :
    (rX_bits (rvReg 5)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read6 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x6 = some v) :
    (rX_bits (rvReg 6)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read7 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x7 = some v) :
    (rX_bits (rvReg 7)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read10 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x10 = some v) :
    (rX_bits (rvReg 10)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read11 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x11 = some v) :
    (rX_bits (rvReg 11)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read12 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x12 = some v) :
    (rX_bits (rvReg 12)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read13 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x13 = some v) :
    (rX_bits (rvReg 13)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read14 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x14 = some v) :
    (rX_bits (rvReg 14)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read15 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x15 = some v) :
    (rX_bits (rvReg 15)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read16 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x16 = some v) :
    (rX_bits (rvReg 16)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read17 {m : RAMMachine} {v : Baseline.Address} (h : m.regs.get? .x17 = some v) :
    (rX_bits (rvReg 17)).run m = .ok v m := by
  simp [rvReg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read0 (m : RAMMachine) : (rX_bits (rvReg 0)).run m = .ok 0 m := rfl

theorem jumpFrame {s : Guest} {m : RAMMachine} {base : Baseline.Address}
    (fr : ProtectedFrame s.footprint s.machine m) (i : Nat) :
    ProtectedFrame s.footprint s.machine (jump base m i) :=
  frame_trans (frame_trans fr (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))

theorem branchTarget (base : Baseline.Address) (i j : Nat) (delta : BitVec 13)
    (sum : BitVec.ofNat 64 i + sign_extend (m := 64) delta = BitVec.ofNat 64 j) :
    address base i + sign_extend (m := 64) delta = address base j := by
  simp only [address, BitVec.add_assoc, sum]

end Quic.StreamRead.RISCV64
