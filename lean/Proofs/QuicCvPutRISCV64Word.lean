import Proofs.QuicCvPutRISCV64Ops
import Proofs.QuicCvPutRISCV64Alu
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem execute_store64 (s t : RAMMachine) (imm : BitVec 12) (data : BitVec 64)
    (read : (rX_bits (r 5)).run s = .ok data s)
    (write : (vmem_write (r 12) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r 5) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem store64_mapped (s : RAMMachine) (base physical data : BitVec 64) (imm : BitVec 12)
    (ram : OrdinaryWordWrite s (base + sign_extend (m := 64) imm) physical)
    (aligned : (base + sign_extend (m := 64) imm).toNat % 8 = 0)
    (pointer : s.regs.get? .x12 = some base)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE imm (r 5) (r 12) 8).run s =
      .ok (.Retire_Success ()) (patchWord s physical data) := by
  have rp : (rX_bits (r 12#5)).run s = .ok base s := readX12 pointer
  have rd := readX5 source
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ imm data rd access



inductive WordAt : Nat → Nat → BitVec 12 → Prop
  | at16 : WordAt 16 8 8
  | at24 : WordAt 24 16 16
  | at56 : WordAt 56 24 24
  | at60 : WordAt 60 32 32
  | at64 : WordAt 64 40 40
  | at68 : WordAt 68 48 48
  | at72 : WordAt 72 56 56
  | at76 : WordAt 76 64 64
  | at80 : WordAt 80 72 72
  | at84 : WordAt 84 80 80
  | at120 : WordAt 120 88 88
  | at192 : WordAt 192 96 96
  | at228 : WordAt 228 104 104
  | at264 : WordAt 264 112 112

theorem stepStoreWord {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat} {imm : BitVec 12}
    (row : WordAt i j imm) (v : Address) (ok : requiredSize ≤ (key l s).capacity)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (ptr : t.regs.get? .x12 = some (key l s).output) (data : t.regs.get? .x5 = some v) :
    Executes [writeAt l.actualEntry i (atOffset (key l s).output j) 8] t
      (put (patchWord (put t .nextPC (address l.actualEntry (i+4)))
        (s.physicalAt (atOffset (key l s).output j)) v) .PC (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have pointer := readX12 ptr
  have addr : (key l s).output + sign_extend (m := 64) imm = atOffset (key l s).output j := by
    cases row <;> rfl
  have obs : (observe (.STORE (imm, r 5, r 12, 8))).run t =
      .ok (writeAt l.actualEntry i (atOffset (key l s).output j) 8) t := by
    simp only [observe, run_bind, readPC, pointer, run_pure, addr]
    rfl
  have decoded := decodedSite h f (offset := i) (by cases row <;> decide) pc
  have encoding : inst i = .STORE (imm, r 5, r 12, 8) := by cases row <;> rfl
  rw [encoding] at decoded
  refine .next pc (stepFinish pc decoded obs ?_ ?_) (.stop _)
  · rw [nextAddress]
    refine store64_mapped staged _ _ v imm ?_ ?_ (inStage t _ _ _ (by decide) ptr)
      (inStage t _ _ _ (by decide) data)
    · rw [addr]
      exact h.wordGrant staged f' ok j (by cases row <;> decide)
    · rw [addr]
      have align := h.geometry.outputAligned
      have bound : j < 154 ∧ j % 8 = 0 := by cases row <;> decide
      have fits := onSuccess h.geometry ok
      change 154 ≤ (key l s).extent at fits
      rw [offset_nat h.geometry.validOutput (show j < (key l s).extent by omega)]
      omega
  · exact read_put _ _ _

end Quic.CvPut.RISCV64
