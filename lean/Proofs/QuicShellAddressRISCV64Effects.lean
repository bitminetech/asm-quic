import Proofs.RISCV64WordRAM
import Expected.QuicShellAddressRISCV64

noncomputable section

namespace Quic.ShellAddress.RISCV64

open Quic.ShellSockaddr (Address)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address

private abbrev r : BitVec 5 → regidx := .Regidx

set_option linter.unusedSimpArgs false

theorem read1 (s : RAMMachine) (value : Address) (known : s.regs.get? .x1 = some value) :
    (rX_bits (r 1)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 value known]

theorem read10 (s : RAMMachine) (value : Address) (known : s.regs.get? .x10 = some value) :
    (rX_bits (r 10)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 value known]

theorem read11 (s : RAMMachine) (value : Address) (known : s.regs.get? .x11 = some value) :
    (rX_bits (r 11)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 value known]

theorem read12 (s : RAMMachine) (value : Address) (known : s.regs.get? .x12 = some value) :
    (rX_bits (r 12)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 value known]

theorem read13 (s : RAMMachine) (value : Address) (known : s.regs.get? .x13 = some value) :
    (rX_bits (r 13)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 value known]

theorem read14 (s : RAMMachine) (value : Address) (known : s.regs.get? .x14 = some value) :
    (rX_bits (r 14)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 value known]

theorem read15 (s : RAMMachine) (value : Address) (known : s.regs.get? .x15 = some value) :
    (rX_bits (r 15)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 value known]

theorem write10 (s : RAMMachine) (value : Address) :
    (wX_bits (r 10) value).run s = .ok () (put s .x10 value) := rfl

theorem write13 (s : RAMMachine) (value : Address) :
    (wX_bits (r 13) value).run s = .ok () (put s .x13 value) := rfl

theorem write14 (s : RAMMachine) (value : Address) :
    (wX_bits (r 14) value).run s = .ok () (put s .x14 value) := rfl

theorem write15 (s : RAMMachine) (value : Address) :
    (wX_bits (r 15) value).run s = .ok () (put s .x15 value) := rfl

theorem write12 (s : RAMMachine) (value : Address) :
    (wX_bits (r 12) value).run s = .ok () (put s .x12 value) := rfl

theorem srli8 (s : RAMMachine) (a : Address)
    (val : (rX_bits (r 12)).run s = .ok a s) :
    (execute_SHIFTIOP 8 (r 12) (r 13) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x13 (a >>> (8 : Nat))) := by
  simp only [execute_SHIFTIOP, run_bind, val, run_pure]
  rfl

theorem slli8 (s : RAMMachine) (a : Address)
    (val : (rX_bits (r 14)).run s = .ok a s) :
    (execute_SHIFTIOP 8 (r 14) (r 14) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x14 (a <<< (8 : Nat))) := by
  simp only [execute_SHIFTIOP, run_bind, val, run_pure]
  rfl

theorem mask13 (s : RAMMachine) (a : Address)
    (val : (rX_bits (r 13)).run s = .ok a s) :
    (execute_ITYPE 255 (r 13) (r 13) .ANDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (a &&& 255#64)) := by
  simp only [execute_ITYPE, run_bind, val, run_pure]
  rfl

theorem mask12 (s : RAMMachine) (a : Address)
    (val : (rX_bits (r 12)).run s = .ok a s) :
    (execute_ITYPE 255 (r 12) (r 14) .ANDI).run s =
      .ok (.Retire_Success ()) (put s .x14 (a &&& 255#64)) := by
  simp only [execute_ITYPE, run_bind, val, run_pure]
  rfl

theorem mergePort (s : RAMMachine) (a b : Address)
    (aVal : (rX_bits (r 13)).run s = .ok a s) (bVal : (rX_bits (r 14)).run s = .ok b s) :
    (execute_RTYPE (r 14) (r 13) (r 12) .OR).run s =
      .ok (.Retire_Success ()) (put s .x12 (a ||| b)) := by
  simp only [execute_RTYPE, run_bind, aVal, bVal, run_pure]
  rfl

theorem li14 (s : RAMMachine) (imm : BitVec 6) :
    (execute_ITYPE (imm.signExtend 12) (r 0) (r 14) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x14 ((imm.signExtend 12).signExtend 64)) := by
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_ITYPE, run_bind, zero, run_pure]
  have h : 0#64 + sign_extend (m := 64) (imm.signExtend 12) =
      (imm.signExtend 12).signExtend 64 := by
    change 0#64 + (imm.signExtend 12).signExtend 64 = _
    rw [BitVec.zero_add]
  rw [h, write14]
  rfl

theorem li13 (s : RAMMachine) (imm : BitVec 6) :
    (execute_ITYPE (imm.signExtend 12) (r 0) (r 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 ((imm.signExtend 12).signExtend 64)) := by
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_ITYPE, run_bind, zero, run_pure]
  have h : 0#64 + sign_extend (m := 64) (imm.signExtend 12) =
      (imm.signExtend 12).signExtend 64 := by
    change 0#64 + (imm.signExtend 12).signExtend 64 = _
    rw [BitVec.zero_add]
  rw [h, write13]
  rfl

theorem liZero (s : RAMMachine) :
    (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (0#64)) := rfl

set_option maxHeartbeats 2000000 in
theorem executeLoad (s : RAMMachine) (imm : BitVec 12) (dst : regidx) (n : Nat) (unsigned : Bool)
    (width : (n ≤b LeanRV64D.Functions.xlen_bytes) = true)
    (data : BitVec (8 * n))
    (access : (vmem_read (r 10) (imm.signExtend 64) n
      (.Load .Data) false false false).run s = .ok (.Ok data) s)
    (t : RAMMachine)
    (write : (wX_bits dst (extend_value unsigned data)).run s = .ok () t) :
    (execute_LOAD imm (r 10) dst unsigned n).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    rw [width]
    rfl
  simp only [execute_LOAD, run_bind, checked]
  erw [access]
  change (wX_bits dst (extend_value unsigned data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

theorem permit_jump (s : RAMMachine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

theorem return_to_link (s : RAMMachine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (r 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (r 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPad]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

end Quic.ShellAddress.RISCV64
