import Proofs.QuicTlsHashRISCV64Fetch
import Proofs.RISCV64WordRAM

/-! Scalar and word-store effects adapted from the pinned sibling
Discv5BucketRISCV64Execute and Discv5BucketRISCV64RAM. -/
noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
variable {profile : LinkProfile}

theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some base) (addressAt : base + offset = address) (word : Address) :
    (vmem_write (.Regidx 2) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 2#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some base) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg (.Regidx 2) 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (scalar (.ITYPE (imm, src, dst, .ADDI))).run s = .ok (.Retire_Success ()) t := by
  simp only [scalar, execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl

theorem jump_link {s : RAMMachine} (imm : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (scalar (.JAL (imm, .Regidx 1))).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + imm.signExtend 64)) .x1 fall) := by
  have jump := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [scalar, execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rfl

end Quic.TlsHash.RISCV64
