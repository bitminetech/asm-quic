import Proofs.QuicHeapAllocRISCV64Step

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false

def branchCond (lhs rhs : Address) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem executeBranch (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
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


theorem one_branch {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off lhs rhs dest : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (imm : BitVec 13) (op : bop) (supports : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (encoding : instructionAt off = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), op))
    (target : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry dest)
    (even : dest % 2 = 0) :
    let taken := branchCond x y op
    let t := if taken then jumpStep load.actualEntry off s (address load.actualEntry dest)
      else skipStep load.actualEntry off s
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (if taken then dest else off+4) := by
  dsimp only
  let staged := stage load.actualEntry off s
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live staged f).2.1
  have pc : staged.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have align := target.symm ▸ address_aligned entry dest even
  have result := executeBranch staged _ imm _ _ x y pc
    (stage_reads _ _ _ _ leftKnown left) (stage_reads _ _ _ _ rightKnown right)
    align compressed op supports
  rw [target] at result
  have effect : (executeLeaf (instructionAt off)).run staged =
      .ok (.Retire_Success ()) (if branchCond x y op
        then put staged .nextPC (address load.actualEntry dest) else staged) := by
    rw [encoding]
    rcases supports with rfl | rfl | rfl | rfl <;> exact result
  cases take : branchCond x y op
  · simp only [take, Bool.false_eq_true, if_false] at effect ⊢
    exact one_skip entry h site effect
  · simp only [take, if_true] at effect ⊢
    obtain ⟨run, pc, frame⟩ := one_jump entry h site (address load.actualEntry dest) effect
    exact ⟨run, ⟨pc, frame, ((h.known.set _ _).set _ _).set _ _⟩⟩

end Quic.HeapAlloc.RISCV64
