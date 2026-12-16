import Proofs.RISCV64ResidentWord
import Proofs.QuicActionRISCV64Memory

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {x : Guest} {s : RAMMachine}

def moved (s : RAMMachine) (pc : Address) := put (put s .nextPC pc) .PC pc

def advance (s : RAMMachine) (pc : Address) (reg : Register) (v : RegisterType reg) :=
  put (put (put s .nextPC pc) reg v) .PC pc

def stored (s : RAMMachine) (pc physical v : Address) :=
  put (patchWord (put s .nextPC pc) physical v) .PC pc

abbrev Fr (x : Guest) (s : RAMMachine) := ResidentFrame x.footprint x.machine s

theorem Fr.stage (f : Fr x s) (pc : Address) : Fr x (put s .nextPC pc) :=
  resident_trans f (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem Fr.moved (f : Fr x s) (pc : Address) : Fr x (moved s pc) :=
  resident_trans (Fr.stage f pc) (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem Fr.advance (f : Fr x s) (pc : Address) (reg : Register)
    (v : RegisterType reg) (hr : ScratchRegister reg) : Fr x (advance s pc reg v) :=
  resident_trans (Fr.stage f pc) (resident_trans (resident_put _ _ _ _ hr)
    (resident_put _ _ _ _ (by simp [ScratchRegister])))

theorem Fr.stored (f : Fr x s) (h : Entry l x) (pc a v : Address)
    (mem : (a,8) ∈ expectedWrites (key l x)) : Fr x (stored s pc (x.physical a) v) :=
  resident_trans (Fr.stage f pc) (resident_trans (resident_patchWord _ _ _ _
    (fun j hj => (h.storeLayout a mem j hj).2)) (resident_put _ _ _ _ (by simp [ScratchRegister])))

theorem regsPatch (m : RAMMachine) (p v : Address) : (patchWord m p v).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m with
  | nil => rfl
  | cons i is ih => exact (ih _).trans rfl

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





theorem putPut (s : RAMMachine) (r : Register) (a b : RegisterType r) :
    put (put s r a) r b = put s r b := by
  have h : (s.regs.insert r a).insert r b = s.regs.insert r b := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases eq : k = r
    · subst k; simp
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm eq]
  simp only [put, h]

theorem read5 {m : RAMMachine} {v : Address} (h : m.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read6 {m : RAMMachine} {v : Address} (h : m.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read7 {m : RAMMachine} {v : Address} (h : m.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read10 {m : RAMMachine} {v : Address} (h : m.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read11 {m : RAMMachine} {v : Address} (h : m.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read12 {m : RAMMachine} {v : Address} (h : m.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read13 {m : RAMMachine} {v : Address} (h : m.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read14 {m : RAMMachine} {v : Address} (h : m.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem read15 {m : RAMMachine} {v : Address} (h : m.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run m = .ok v m := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem branchTarget (base : Address) (i j : Nat) (delta : BitVec 13)
    (sum : BitVec.ofNat 64 i + sign_extend (m := 64) delta = BitVec.ofNat 64 j) :
    address base i + sign_extend (m := 64) delta = address base j := by
  simp only [address, BitVec.add_assoc, sum]


theorem one (h : Entry l x) (f : Fr x s)
    (i j : Nat) (site : i ∈ offsets) (fall : i + width i = j)
    (pc : s.regs.get? .PC = some (address l.actualEntry i))
    {event : InstructionEvent}
    (obs : (observe (address l.actualEntry i) (width i) (op i)).run s = .ok event s)
    {mid : RAMMachine} {dest : Address}
    (run : (executeInstruction (op i)).run (put s .nextPC (address l.actualEntry j)) =
      .ok (.Retire_Success ()) mid)
    (atDest : mid.regs.get? .nextPC = some dest) :
    Walk (continuation l) [event] s (put mid .PC dest) := by
  refine single h f i site pc obs (retire_decoded _ _ _ _ _ pc ?_ atDest)
  change (executeInstruction (op i)).run (put s .nextPC (address (address l.actualEntry i) (width i))) = _
  rw [address_assoc, fall]; exact run

theorem branch (h : Entry l x) (f : Fr x s) (i j k : Nat)
    (site : i ∈ offsets) (fall : i + width i = j) (even : k % 2 = 0)
    (pc : s.regs.get? .PC = some (address l.actualEntry i)) (imm : BitVec 13)
    (offset : BitVec.ofNat 64 i + sign_extend (m := 64) imm = BitVec.ofNat 64 k)
    (b : bop) (which : b = .BGEU ∨ b = .BLTU ∨ b = .BEQ ∨ b = .BNE)
    (lhs rhs : regidx) (a c : Address)
    (exec : executeInstruction (op i) = execute_BTYPE imm rhs lhs b)
    (ra : (rX_bits lhs).run (put s .nextPC (address l.actualEntry j)) =
      .ok a (put s .nextPC (address l.actualEntry j)))
    (rc : (rX_bits rhs).run (put s .nextPC (address l.actualEntry j)) =
      .ok c (put s .nextPC (address l.actualEntry j)))
    {event : InstructionEvent}
    (obs : (observe (address l.actualEntry i) (width i) (op i)).run s = .ok event s) :
    Walk (continuation l) [event] s
      (moved s (address l.actualEntry (if branchCond a c b then k else j))) := by
  let q := put s .nextPC (address l.actualEntry j)
  have target := branchTarget l.actualEntry i k imm offset
  have align : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [target]; exact codeAligned _ h.align _ even
  have qpc : q.regs.get? .PC = some (address l.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have act := executeBranch q (address l.actualEntry i) imm lhs rhs a c qpc ra rc
    align (zca_of_frame (Fr.stage f _).protectedFrame h.misa) b which
  rw [target, ← exec] at act
  by_cases taken : branchCond a c b = true
  · simp only [taken, if_true] at act ⊢
    have run := one h f i j site fall pc obs act (read_put _ _ _)
    simpa only [moved,q,putPut] using run
  · simp only [taken, if_false] at act ⊢
    exact one h f i j site fall pc obs act (read_put _ _ _)

end Quic.Action.RISCV64
