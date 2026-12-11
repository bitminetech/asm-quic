import Proofs.QuicCrxTouchesRISCV64Fetch
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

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
theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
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

set_option linter.unusedSimpArgs false in
theorem branchEQ (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BEQ).run s =
      .ok (.Retire_Success ()) (if lhs = rhs then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs = rhs <;> simp [h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem readWord (mapping : LinuxMapping) (s : RAMMachine) (pointer : Address)
    (imm : BitVec 12) (off : Address) (src dst : regidx) (immSign : sign_extend imm = off)
    (source : (rX_bits src).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (flags : ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s (pointer + off) 8 (.Load .Data))
    (aligned : (pointer + off).toNat % 8 = 0) :
    (execute_LOAD imm src dst false 8).run s =
      ((wX_bits dst (mappedBytes mapping (pointer + off) 8)) >>= fun _ =>
        pure (.Retire_Success ())).run s := by
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := flags
  have word := registerWordRead src source unmasked status mode atStatus mp user translateMode ram aligned
  have widthCheck : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  unfold execute_LOAD
  simp only [run_bind]
  erw [widthCheck]
  simp only [immSign]
  erw [word]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ data : Address, extend_value false data = data from
    fun data => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  rw [run_bind]
  rfl

theorem storeWord (s : RAMMachine) (pointer physical value : Address)
    (base src : regidx) (rp : (rX_bits base).run s = .ok pointer s)
    (rd : (rX_bits src).run s = .ok value s)
    (ram : OrdinaryWordWrite s pointer physical) (aligned : pointer.toNat % 8 = 0) :
    (execute_STORE 0 src base 8).run s = .ok (.Retire_Success ()) (patchWord s physical value) := by
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  have off : pointer + sign_extend (m := 64) 0#12 = pointer := by rw [show sign_extend (m := 64) 0#12 = 0#64 from rfl, BitVec.add_zero]
  have access : (vmem_write base (sign_extend (m := 64) 0#12) 8 value (.Store .Data)
        false false false).run s = .ok (.Ok true) (patchWord s physical value) := by
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, off, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = value := by
    change (value.extractLsb' 0 64).setWidth 64 = value
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, rd]
  erw [low, access]
  rfl

end Quic.CrxTouches.RISCV64
