import Proofs.QuicMaybeKeyUpdateRISCV64Regs

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Sail.ConcurrencyInterfaceV1.PreSail

theorem load_word {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : ValidReg rd)
    (scope : readAt m (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) false 8).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd (mappedBytes (view p s) (pointer+sign_extend (m := 64) imm) 8))) := by
  obtain ⟨ram,unmasked⟩ := entry.reads s frame _ 8 scope
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := entry.readProfile s frame
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem load_byte {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : ValidReg rd)
    (scope : readAt m (pointer+sign_extend (m := 64) imm) 1)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 1 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 1).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (view p s) (pointer+sign_extend (m := 64) imm) 1).zeroExtend 64))) := by
  obtain ⟨ram,unmasked⟩ := entry.reads s frame _ 1 scope
  obtain ⟨status, mode, atStatus, mp, user, translation⟩ := entry.readProfile s frame
  have access := registerWidth1Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 8, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem virtual_write8 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (address : Address) (scope : writeAt m address 8)
    (aligned : address.toNat % 8 = 0) (value : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (p.physical address) 8 value) := by
  have ram := entry.stores s frame address 8 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, user, selected⟩ := entry.readProfile s frame
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := Quic.RISCV64.LinuxRAM.read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 63 0 = value := by
    change value.extractLsb' 0 64 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem store8 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : writeAt m (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s =
      .ok (.Retire_Success ()) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 8
        (value.setWidth (8*8))) := by
  have grant := entry.stores s frame _ 8 scope
  have unm := grant.unmasked
  have writes := virtual_write8 entry frame _ scope align value
  have access :
      (vmem_write base (sign_extend imm) 8 (value.setWidth (8*8)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 8 (value.setWidth (8*8))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8*8) =
      value.setWidth (8*8) := by
    change (value.extractLsb' 0 64).setWidth 64 = value.setWidth 64
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl


theorem virtual_write1 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (address : Address) (scope : writeAt m address 1)
    (aligned : address.toNat % 1 = 0) (value : BitVec 8) :
    (vmem_write_addr (.Virtaddr address) 1 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (p.physical address) 1 value) := by
  have ram := entry.stores s frame address 1 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, user, selected⟩ := entry.readProfile s frame
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_width1_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 7 0 = value := by
    change value.extractLsb' 0 8 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem store1 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : AccessFrame m s (writes p m))
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : writeAt m (pointer+sign_extend (m := 64) imm) 1)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 1 = 0) :
    (execute_STORE imm src base 1).run s =
      .ok (.Retire_Success ()) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 1
        (value.setWidth (8*1))) := by
  have grant := entry.stores s frame _ 1 scope
  have unm := grant.unmasked
  have writes := virtual_write1 entry frame _ scope align (value.setWidth 8)
  have access :
      (vmem_write base (sign_extend imm) 1 (value.setWidth (8*1)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 1 (value.setWidth (8*1))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8*1) =
      value.setWidth (8*1) := by
    change (value.extractLsb' 0 8).setWidth 8 = value.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

end Quic.MaybeKeyUpdate.RISCV64
