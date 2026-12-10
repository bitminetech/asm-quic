import Proofs.QuicNonceRISCV64Decode
import Proofs.QuicNonceRISCV64RAM

noncomputable section
namespace Quic.Nonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem read1 (s : RAMMachine) (v : Address) (known : s.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 v known]

theorem read5 (s : RAMMachine) (v : Address) (known : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v known]

theorem read10 (s : RAMMachine) (v : Address) (known : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v known]

theorem read11 (s : RAMMachine) (v : Address) (known : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v known]

theorem read12 (s : RAMMachine) (v : Address) (known : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]

theorem read13 (s : RAMMachine) (v : Address) (known : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]

theorem read14 (s : RAMMachine) (v : Address) (known : s.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v known]

theorem read15 (s : RAMMachine) (v : Address) (known : s.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v known]

theorem read16 (s : RAMMachine) (v : Address) (known : s.regs.get? .x16 = some v) :
    (rX_bits (r 16)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 v known]

theorem read17 (s : RAMMachine) (v : Address) (known : s.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v known]

theorem effect_loadIVLow (s : RAMMachine) (data : BitVec 64)
    (access : (vmem_read (r 10) 16 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 16 (r 10) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 (data)) := by
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, checked]
  erw [access]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  have extended : extend_value (k_n := 64) false data = data := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rw [extended]
  rfl

theorem effect_loadIVHigh (s : RAMMachine) (data : BitVec 32)
    (access : (vmem_read (r 10) 24 4 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 24 (r 10) (r 14) true 4).run s =
      .ok (.Retire_Success ()) (put s .x14 (data.zeroExtend 64)) := by
  have checked : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, checked]
  erw [access]
  change (wX_bits _ (extend_value true data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rfl

theorem effect_loadNumber (s : RAMMachine) (data : BitVec 64)
    (access : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 (data)) := by
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, checked]
  erw [access]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  have extended : extend_value (k_n := 64) false data = data := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rw [extended]
  rfl

theorem effect_readByte (s : RAMMachine) (data : BitVec 8)
    (access : (vmem_read (r 15) 0 1 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 15) (r 16) true 1).run s =
      .ok (.Retire_Success ()) (put s .x16 (data.zeroExtend 64)) := by
  have checked : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, checked]
  erw [access]
  change (wX_bits _ (extend_value true data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rfl

theorem effect_storeIVLow (s t : RAMMachine) (data : Address)
    (source : (rX_bits (r 13)).run s = .ok data s)
    (access : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 63 0).setWidth 64 = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    all_goals simp
  simp only [execute_STORE, run_bind, run_pure, checked, source]
  erw [low, access]
  rfl

theorem effect_storeIVHigh (s t : RAMMachine) (data : Address)
    (source : (rX_bits (r 14)).run s = .ok data s)
    (access : (vmem_write (r 12) 8 4 (data.setWidth 32) (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (execute_STORE 8 (r 14) (r 12) 4).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 31 0).setWidth 32 = (data.setWidth 32) := by
    change (data.extractLsb' 0 32).setWidth 32 = (data.setWidth 32)
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    all_goals simp
  simp only [execute_STORE, run_bind, run_pure, checked, source]
  erw [low, access]
  rfl

theorem effect_storePadding (s t : RAMMachine) (data : Address)
    (source : (rX_bits (r 0)).run s = .ok data s)
    (access : (vmem_write (r 12) 12 4 (data.setWidth 32) (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (execute_STORE 12 (r 0) (r 12) 4).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 31 0).setWidth 32 = (data.setWidth 32) := by
    change (data.extractLsb' 0 32).setWidth 32 = (data.setWidth 32)
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    all_goals simp
  simp only [execute_STORE, run_bind, run_pure, checked, source]
  erw [low, access]
  rfl

theorem effect_writeByte (s t : RAMMachine) (data : Address)
    (source : (rX_bits (r 16)).run s = .ok data s)
    (access : (vmem_write (r 15) 0 1 (data.setWidth 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (execute_STORE 0 (r 16) (r 15) 1).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 7 0).setWidth 8 = (data.setWidth 8) := by
    change (data.extractLsb' 0 8).setWidth 8 = (data.setWidth 8)
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    all_goals simp
  simp only [execute_STORE, run_bind, run_pure, checked, source]
  erw [low, access]
  rfl

theorem registerWordWrite {s : RAMMachine} {address physical : Address} (word : Address)
    (source : (rX_bits (r 12)).run s = .ok address s)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0) :
    (vmem_write (r 12) 0 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  change (rX_bits (.Regidx 12#5)).run s = .ok address s at source
  simp only [EStateM.run] at source unm writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, source, unm, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem effect_initIndex (s : RAMMachine) (a : Address) (source : (rX_bits (r 0)).run s = .ok a s) :
    (execute_ITYPE (0) (r 0) (r 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (a + (0))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_initShift (s : RAMMachine) (a : Address) (source : (rX_bits (r 0)).run s = .ok a s) :
    (execute_ITYPE (56) (r 0) (r 14) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x14 (a + (56))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_startAddress (s : RAMMachine) (a : Address) (source : (rX_bits (r 12)).run s = .ok a s) :
    (execute_ITYPE (4) (r 12) (r 15) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x15 (a + (4))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_increment (s : RAMMachine) (a : Address) (source : (rX_bits (r 13)).run s = .ok a s) :
    (execute_ITYPE (1) (r 13) (r 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (a + (1))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_decrement (s : RAMMachine) (a : Address) (source : (rX_bits (r 14)).run s = .ok a s) :
    (execute_ITYPE (-8) (r 14) (r 14) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x14 (a + (-8))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_clearStatus (s : RAMMachine) (a : Address) (source : (rX_bits (r 0)).run s = .ok a s) :
    (execute_ITYPE (0) (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a + (0))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rfl

theorem effect_addIndex (s : RAMMachine) (a b : Address)
    (first : (rX_bits (r 15)).run s = .ok a s)
    (second : (rX_bits (r 13)).run s = .ok b s) :
    (execute_RTYPE (r 13) (r 15) (r 15) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x15 (a + b)) := by
  simp only [execute_RTYPE, run_bind, first, second, run_pure]
  rfl

theorem effect_selectByte (s : RAMMachine) (a b : Address)
    (first : (rX_bits (r 5)).run s = .ok a s)
    (second : (rX_bits (r 14)).run s = .ok b s) :
    (execute_RTYPE (r 14) (r 5) (r 17) .SRL).run s =
      .ok (.Retire_Success ()) (put s .x17 (a >>> (b.setWidth 6).toNat)) := by
  simp only [execute_RTYPE, run_bind, first, second, run_pure]
  rfl

theorem effect_xorByte (s : RAMMachine) (a b : Address)
    (first : (rX_bits (r 16)).run s = .ok a s)
    (second : (rX_bits (r 17)).run s = .ok b s) :
    (execute_RTYPE (r 17) (r 16) (r 16) .XOR).run s =
      .ok (.Retire_Success ()) (put s .x16 (a ^^^ b)) := by
  simp only [execute_RTYPE, run_bind, first, second, run_pure]
  rfl

theorem effect_branch (s : RAMMachine) (pc shift : Address)
    (count : (rX_bits (r 14)).run s = .ok shift s)
    (atPC : s.regs.get? .PC = some pc)
    (alignment : Sail.BitVec.access (pc - 26) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE (-26) (r 0) (r 14) .BGE).run s =
      .ok (.Retire_Success ()) (if shift.toInt ≥ 0 then put s .nextPC (pc - 26) else s) := by
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  have signed : zopz0zKzJ_s shift 0 = decide (shift.toInt ≥ 0) := rfl
  have sign : sign_extend (m := 64) (-26 : BitVec 13) = (-26 : Address) := by decide +kernel
  simp only [execute_BTYPE, run_bind, run_pure, count, zero, signed]
  by_cases h : shift.toInt ≥ 0
  · simp only [h, decide_true, if_true, run_read s .PC pc atPC, sign, ← BitVec.sub_eq_add_neg]
    simpa only [run_bind, run_read s .PC pc atPC] using permit_jump s _ alignment compressed
  · simp only [h, decide_false, Bool.false_eq_true, if_false, run_pure]
    rfl

end Quic.Nonce.RISCV64
