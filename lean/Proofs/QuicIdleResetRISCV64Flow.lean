import Proofs.QuicIdleResetRISCV64Call
import Proofs.QuicIdleResetRISCV64Leaf

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def branchState (c : Invocation) (s : RAMMachine) (fall target : Nat) (take : Bool) : RAMMachine :=
  let pc := address c.base (if take then target else fall)
  put (put s .nextPC pc) .PC pc

theorem branchAt (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j target : Nat) (word : BitVec 32) (imm : BitVec 13) (rs1 rs2 : regidx) (op : bop) (lhs rhs : Word)
    (catalog : words[j]? = some (word,.BTYPE (imm,rs2,rs1,op)))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (dest : address c.base (4 * j) + imm.signExtend 64 = address c.base (4 * target))
    (left : (rX_bits rs1).run (staged c s j) = .ok lhs (staged c s j))
    (right : (rX_bits rs2).run (staged c s j) = .ok rhs (staged c s j)) :
    Fetched s [plain c (4 * j)] (branchState c s (4 * j + 4) (4 * target) (branchResult lhs rhs op)) ∧
      Frame c (branchState c s (4 * j + 4) (4 * target) (branchResult lhs rhs op)) := by
  have align : Sail.BitVec.access (address c.base (4 * j) + imm.signExtend 64) 0 = 0#1 := by
    rw [dest]
    exact codeEven c e target
  have run := branch_equal c e s frame j word imm rs1 rs2 op lhs rhs catalog supported pc align left right
  have endAt : (if branchResult lhs rhs op then address c.base (4 * j) + imm.signExtend 64
              else address c.base (4 * j + 4)) =
      address c.base (if branchResult lhs rhs op then 4 * target else 4 * j + 4) := by
    rw [dest]
    split <;> rfl
  change Fetched s [plain c (4 * j)] (put (put s .nextPC _) .PC _) ∧ Frame c (put (put s .nextPC _) .PC _) at run
  rw [endAt] at run
  exact run

theorem takenPc (c : Invocation) (s : RAMMachine) (a b : Nat) (h : test = true) :
    (branchState c s a b test).regs.get? .PC = some (address c.base b) := by
  rw [h]
  exact read_put _ _ _

theorem fallPc (c : Invocation) (s : RAMMachine) (a b : Nat) (h : test = false) :
    (branchState c s a b test).regs.get? .PC = some (address c.base a) := by
  rw [h]
  exact read_put _ _ _

theorem branchReg (c : Invocation) (s : RAMMachine) (a b : Nat) (test : Bool)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (branchState c s a b test).regs.get? reg = s.regs.get? reg := by
  simp only [branchState,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]

theorem regNext (c : Invocation) (s : RAMMachine) (j : Nat) (reg : Register) (v : RegisterType reg) :
    (doneReg c s j reg v).regs.get? .PC = some (address c.base (4 * j + 4)) :=
  read_put _ _ _

theorem regValue (c : Invocation) (s : RAMMachine) (j : Nat) (reg : Register) (v : RegisterType reg)
    (pc : .PC ≠ reg) : (doneReg c s j reg v).regs.get? reg = some v := by
  have sym : reg ≠ .PC := fun h => pc h.symm
  exact (read_put_other _ _ _ _ sym).trans (read_put _ _ _)

theorem regOther (c : Invocation) (s : RAMMachine) (j : Nat) (rd : Register) (v : RegisterType rd)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (different : reg ≠ rd) :
    (doneReg c s j rd v).regs.get? reg = s.regs.get? reg := by
  simp only [doneReg,staged,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
    read_put_other _ _ _ _ different]

theorem stageReg (c : Invocation) (s : RAMMachine) (j : Nat) (reg : Register) (next : reg ≠ .nextPC)
    (v : RegisterType reg) (atReg : s.regs.get? reg = some v) :
    (staged c s j).regs.get? reg = some v := (read_put_other _ _ _ _ next).trans atReg

theorem jumpAt (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j target : Nat) (word : BitVec 32) (imm : BitVec 21)
    (catalog : words[j]? = some (word,.JAL (imm,r 0)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (dest : address c.base (4 * j) + imm.signExtend 64 = address c.base (4 * target)) :
    Fetched s [plain c (4 * j)] (jumped c s j (address c.base (4 * target)) false) ∧
      Frame c (jumped c s j (address c.base (4 * target)) false) := by
  have aligned : Sail.BitVec.access (address c.base (4 * j) + imm.signExtend 64) 0 = 0#1 := by
    rw [dest]
    exact codeEven c e target
  have run := jump_equal c e s frame j word imm false catalog pc aligned
  change Fetched s [plain c (4 * j)] (jumped c s j (address c.base (4 * j) + imm.signExtend 64) false) ∧
    Frame c (jumped c s j (address c.base (4 * j) + imm.signExtend 64) false) at run
  rwa [dest] at run

end Quic.IdleReset.RISCV64
