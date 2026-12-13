import Proofs.QuicRecvPNRISCV64Sites

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def branchAfter (s : RAMMachine) (target : Address) (taken : Prop) [Decidable taken] : RAMMachine :=
  if taken then put s .nextPC target else s

theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhs rhs : regidx)
    (a b : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (scalar (.BTYPE (imm,rhs,lhs,.BLTU))).run s =
      .ok (.Retire_Success ()) (branchAfter s (pc + sign_extend imm) (a.toNat < b.toNat)) := by
  have jump := permit_jump s _ aligned compressed
  change (execute_BTYPE imm rhs lhs .BLTU).run s = _
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : a.toNat < b.toNat <;>
    simp [branchAfter, zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem branchGE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhs rhs : regidx)
    (a b : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (scalar (.BTYPE (imm,rhs,lhs,.BGEU))).run s =
      .ok (.Retire_Success ()) (branchAfter s (pc + sign_extend imm) (b.toNat ≤ a.toNat)) := by
  have jump := permit_jump s _ aligned compressed
  change (execute_BTYPE imm rhs lhs .BGEU).run s = _
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : b.toNat ≤ a.toNat <;>
    simp [branchAfter, zopz0zKzJ_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem branchEQ (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhs rhs : regidx)
    (a b : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (scalar (.BTYPE (imm,rhs,lhs,.BEQ))).run s =
      .ok (.Retire_Success ()) (branchAfter s (pc + sign_extend imm) (a = b)) := by
  have jump := permit_jump s _ aligned compressed
  change (execute_BTYPE imm rhs lhs .BEQ).run s = _
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : a = b <;>
    simp [branchAfter, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem branchNE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhs rhs : regidx)
    (a b : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (scalar (.BTYPE (imm,rhs,lhs,.BNE))).run s =
      .ok (.Retire_Success ()) (branchAfter s (pc + sign_extend imm) (a ≠ b)) := by
  have jump := permit_jump s _ aligned compressed
  change (execute_BTYPE imm rhs lhs .BNE).run s = _
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : a = b <;>
    simp [branchAfter, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem jumpEffect {s t : RAMMachine} {pc next : Address} {dst : regidx} (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (writes : (wX_bits dst next).run (put s .nextPC (pc+sign_extend imm)) = .ok () t) :
    (scalar (.JAL (imm,dst))).run s = .ok (.Retire_Success ()) t := by
  change (execute_JAL imm dst).run s = _
  simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read s .nextPC next atNext,
    run_read s .PC pc atPC, permit_jump s _ aligned compressed, writes]

end Quic.RecvPN.RISCV64
