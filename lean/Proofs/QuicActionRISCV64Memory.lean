import Proofs.RISCV64ResidentWord
import Proofs.QuicActionRISCV64Mode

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

theorem load64 (h : Entry l x) (frame : ResidentFrame x.footprint x.machine s)
    (same : s.mem = x.machine.mem) (base : regidx) (ptr : Address) (im : BitVec 12)
    (rp : (rX_bits base).run s = .ok ptr s)
    (grant : (ptr + im.signExtend 64, 8) ∈ expectedReads .linuxRV (key l x))
    (align : (ptr + im.signExtend 64).toNat % 8 = 0) :
    (vmem_read base (im.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (word x (ptr + im.signExtend 64))) s := by
  obtain ⟨status, ms, mp⟩ := h.mstatus
  obtain ⟨mode, m⟩ := h.mode
  obtain ⟨ordinary, raw⟩ := h.read _ frame _ _ grant
  have agree : view x s = view x x.machine := by unfold view; rw [same]
  rw [agree] at ordinary
  exact registerWordRead base rp raw status mode
    ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans ms) mp
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.user)
    (userMode frame.1 ms m) ordinary align

theorem signedWord (data : BitVec 64) : extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem store64 (h : Entry l x) (frame : ResidentFrame x.footprint x.machine s)
    (base src : regidx) (ptr data : Address) (im : BitVec 12)
    (rp : (rX_bits base).run s = .ok ptr s)
    (rd : (rX_bits src).run s = .ok data s)
    (grant : (ptr + im.signExtend 64, 8) ∈ expectedWrites (key l x))
    (align : (ptr + im.signExtend 64).toNat % 8 = 0) :
    (execute_STORE im src base 8).run s =
      .ok (.Retire_Success ()) (patchWord s (x.physical (ptr + im.signExtend 64)) data) := by
  have ram := h.store s frame _ grant
  have unm := ram.unmasked
  have writes := virtualWordWrite ram align data
  have access : (vmem_write base (im.signExtend 64) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s (x.physical (ptr + im.signExtend 64)) data) := by
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have widthOK : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, widthOK, rd]
  erw [low, access]
  rfl

end Quic.Action.RISCV64
