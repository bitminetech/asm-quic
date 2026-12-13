import Proofs.QuicCrxCompactRISCV64Steps

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def branchCond (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem executeBranch (s : RAMMachine) (pc : Word) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Word) (atPC : s.regs.get? .PC = some pc)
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

theorem direct_jump (s : RAMMachine) (pc next : Word) (displacement : BitVec 21)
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

theorem read1 {m : RAMMachine} {v : Word} (h : m.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read5 {m : RAMMachine} {v : Word} (h : m.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read6 {m : RAMMachine} {v : Word} (h : m.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read7 {m : RAMMachine} {v : Word} (h : m.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read10 {m : RAMMachine} {v : Word} (h : m.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read11 {m : RAMMachine} {v : Word} (h : m.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read12 {m : RAMMachine} {v : Word} (h : m.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read13 {m : RAMMachine} {v : Word} (h : m.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read14 {m : RAMMachine} {v : Word} (h : m.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read15 {m : RAMMachine} {v : Word} (h : m.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read16 {m : RAMMachine} {v : Word} (h : m.regs.get? .x16 = some v) :
    (rX_bits (r 16)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read17 {m : RAMMachine} {v : Word} (h : m.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read0 (m : RAMMachine) : (rX_bits (r 0)).run m = .ok 0 m := rfl


def jumpTo (m : RAMMachine) (target : Word) : RAMMachine :=
  retired (put m .nextPC target) target

structure Jumped (s : Guest) (m t : RAMMachine) (target : Word) : Prop where
  frame : Framed s t
  pc : Holds t .PC target
  mem : t.mem = m.mem
  kept : ∀ k, k ≠ .nextPC → k ≠ .PC → t.regs.get? k = m.regs.get? k

theorem Jumped.keep {s : Guest} {m t : RAMMachine} {target : Word} {k : Register} {v : RegisterType k}
    (j : Jumped s m t target) (h : Holds m k v) (hn : k ≠ .nextPC) (hp : k ≠ .PC) : Holds t k v :=
  (j.kept k hn hp).trans h

theorem jumpFrame {s : Guest} {m : RAMMachine} (fr : Framed s m) (target : Word) :
    Jumped s m (jumpTo m target) target := by
  refine ⟨frame_trans fr (frame_trans (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
    (frame_put _ _ .PC _ (by simp [ScratchRegister]))), read_put _ _ _, rfl, ?_⟩
  intro k hn hp
  exact (read_put_other _ _ _ _ hp).trans (read_put_other _ _ _ _ hn)

theorem branchStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : Framed s m) (i j : Nat)
    (site : i ∈ offsets) (targetEven : j % 2 = 0) (pc : At l.actualEntry m i)
    (imm : BitVec 13) (target : offset l.actualEntry i + sign_extend (m := 64) imm = offset l.actualEntry j)
    (op : bop) (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (left right : regidx) (a b : Word)
    (dec : decodedAt i = .BTYPE (imm,right,left,op))
    (ha : (rX_bits left).run (staged l.actualEntry m i) = .ok a (staged l.actualEntry m i))
    (hb : (rX_bits right).run (staged l.actualEntry m i) = .ok b (staged l.actualEntry m i)) :
    let next := offset l.actualEntry (if branchCond a b op then j else i+4)
    ∃ t, Executes l s [plain l.actualEntry i] m t ∧ Jumped s m t next := by
  let q := staged l.actualEntry m i
  have fq : Framed s q := afterStaging fr
  have aligned : Sail.BitVec.access (offset l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [target]
    exact siteAligned entry.1 j targetEven
  have act := executeBranch q (offset l.actualEntry i) imm left right a b
    (stagedPC pc) ha hb aligned (zca_of_frame fq entry.1.misa) op which
  rw [target] at act
  have obs := observePlain pc (.BTYPE (imm,right,left,op)) rfl
  have actual (t : Word) : retired (put q .nextPC t) t = jumpTo m t := by
    unfold q staged jumpTo
    rw [putPut]
  by_cases go : branchCond a b op = true
  · simp only [if_pos go] at act ⊢
    have run := stepOne entry fr i site pc _ dec _ _ obs act (read_put _ _ _)
    rw [actual] at run
    exact ⟨_, run, jumpFrame fr _⟩
  · simp only [if_neg go] at act ⊢
    exact ⟨_, stepOne entry fr i site pc _ dec _ _ obs act (read_put _ _ _), jumpFrame fr _⟩

theorem jumpStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : Framed s m) (i j : Nat)
    (site : i ∈ offsets) (targetEven : j % 2 = 0) (pc : At l.actualEntry m i)
    (imm : BitVec 21) (target : offset l.actualEntry i + sign_extend (m := 64) imm = offset l.actualEntry j)
    (dec : decodedAt i = .JAL (imm,r 0)) :
    ∃ t, Executes l s [plain l.actualEntry i] m t ∧ Jumped s m t (offset l.actualEntry j) := by
  let q := staged l.actualEntry m i
  have fq : Framed s q := afterStaging fr
  have aligned : Sail.BitVec.access (offset l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [target]
    exact siteAligned entry.1 j targetEven
  have act := direct_jump q (offset l.actualEntry i) (offset l.actualEntry (i+4)) imm
    (stagedPC pc) (read_put _ _ _) aligned (zca_of_frame fq entry.1.misa)
  rw [target] at act
  have run := stepOne entry fr i site pc _ dec _ _ (observePlain pc (.JAL (imm,r 0)) rfl) act (read_put _ _ _)
  exact ⟨_, by simpa only [q, staged, putPut, jumpTo] using run, jumpFrame fr _⟩

theorem retStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : Framed s m) (i : Nat) (site : i ∈ offsets)
    (pc : At l.actualEntry m i) (dec : decodedAt i = .JALR (0,r 1,r 0)) :
    ∃ t, Executes l s [plain l.actualEntry i] m t ∧ Jumped s m t (resume l) := by
  let q := staged l.actualEntry m i
  have fq : Framed s q := afterStaging fr
  have link : q.regs.get? .x1 = some (resume l) :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans entry.1.link
  have exec := run_link_return q _ _ link (read_put _ _ _)
    (halfword_aligned_of_toNat (resume l) entry.1.returnAligned) (zca_of_frame fq entry.1.misa)
    (landing_disabled_of_frame fq entry.1.misa entry.1.senvcfg entry.1.menvcfg entry.1.user)
  have run := stepOne entry fr i site pc _ dec _ _ (observePlain pc (.JALR (0,r 1,r 0)) rfl)
    exec (read_put _ _ _)
  exact ⟨_, by simpa only [q, staged, putPut, jumpTo] using run, jumpFrame fr _⟩

end Quic.CrxCompact.RISCV64
