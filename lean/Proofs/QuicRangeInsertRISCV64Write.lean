import Expected.QuicRangeInsertRISCV64Write
import Proofs.QuicRangeInsertRISCV64Read
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem storeWord (s t : RAMMachine) (imm : BitVec 12) (base src : regidx) (data : BitVec 64)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write base (sign_extend imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem accessWord {s : RAMMachine} {pointer off physical : Address}
    (base : regidx) (value : Address) (rp : (rX_bits base).run s = .ok pointer s)
    (ram : OrdinaryWordWrite s (pointer + off) physical)
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_write base off 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  simp only [EStateM.run] at rp unm writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem write : WriteExpected := by
  intro mapping m pc pointer physical value offset width base src off baseType srcType
    site atPC aligned compressed landing grant s ptr data ram alignWord
  have hoff : offset = 50 ∨ offset = 54 ∨ offset = 68 ∨ offset = 72 ∨ offset = 78 := by
    unfold writeSite at site
    split at site <;> first | contradiction | omega
  rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
    simp only [writeSite, Option.some.injEq, Prod.mk.injEq] at site
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := site
    have decoded := fetch_decode mapping m pc _ (by decide) atPC aligned compressed landing grant
    refine retire_of_fetchDecode _ _ _ _ _ _ atPC decoded ?_ ?_
    · change (execute_STORE _ _ _ 8).run s = _
      have readBase := run_read s _ _ ptr
      have readSource := run_read s _ _ data
      apply storeWord s _ _ _ _ value
      · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, readSource]
      · apply accessWord _ _ _ ram alignWord
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, readBase]
    · exact read_put _ _ _

end Quic.RangeInsert.RISCV64
