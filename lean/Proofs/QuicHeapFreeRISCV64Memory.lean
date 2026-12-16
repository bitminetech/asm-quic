import Proofs.QuicHeapFreeRISCV64Scalar
import Proofs.RISCV64Resident

noncomputable section
namespace Quic.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false

theorem load_word {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd = 17)
    (scope : siteRead (buffers load.actualEntry a) (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) false 8).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd (mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 8))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 8 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 8 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem load_u32 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd = 17)
    (scope : siteRead (buffers load.actualEntry a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 4).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 4).zeroExtend 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 4 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 4 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := registerWidth4Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 32, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem patch_outside (s : RAMMachine) (physical : Address) (w : Nat) (v : BitVec (8*w)) (index : Nat)
    (outside : ∀ i, i < w → index ≠ (physical+BitVec.ofNat 64 i).toNat) :
    (patch s physical w v).mem[index]? = s.mem[index]? := by
  have loop (xs : List Nat) (m : RAMMachine)
      (h : ∀ i ∈ xs, index ≠ (physical+BitVec.ofNat 64 i).toNat) :
      (xs.foldl (fun q i => patchRAM q (physical+BitVec.ofNat 64 i)
        ((v >>> (8 * i)).setWidth 8)) m).mem[index]? = m.mem[index]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))]
      exact patchRAM_outside _ _ _ _ (h i (by simp))
  exact loop _ _ (fun i hi => outside i (List.mem_range.mp hi))

theorem patch_frame {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8*w))
    (access : siteWrite (buffers load.actualEntry a) v w) :
    ResidentFrame a.footprint s (patch s (a.physical v) w data) := by
  have loop (xs : List Nat) (m : RAMMachine) :
      ControlsAgree m (xs.foldl (fun q i => patchRAM q (a.physical v+BitVec.ofNat 64 i)
        ((data >>> (8 * i)).setWidth 8)) m) := by
    induction xs generalizing m with
    | nil => exact (resident_refl a.footprint _).1
    | cons i rest ih => exact controls_trans (controls_patch _ _ _) (ih _)
  refine ⟨loop _ _, ?_, RetainsRAM.patchList s (a.physical v) (List.range w)
    (fun i => (data >>> (8 * i)).setWidth 8)⟩
  intro index seen
  symm
  apply patch_outside
  intro i hi equal
  have away := entry.writesApart v w access i hi
  rw [entry.writeLinear v w access i hi, ← equal] at away
  exact away seen

set_option maxHeartbeats 4000000 in
theorem virtual_write4 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (address : Address) (scope : siteWrite (buffers load.actualEntry a) address 4)
    (aligned : address.toNat % 4 = 0) (value : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (a.physical address) 4 value) := by
  have ram := entry.stores s frame address 4 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := entry.translation s frame
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (entry.live s frame).1
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_width4_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 31 0 = value := by
    change value.extractLsb' 0 32 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]


set_option maxHeartbeats 4000000 in
theorem virtual_write8 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (address : Address) (scope : siteWrite (buffers load.actualEntry a) address 8)
    (aligned : address.toNat % 8 = 0) (value : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (a.physical address) 8 value) := by
  have ram := entry.stores s frame address 8 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := entry.translation s frame
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (entry.live s frame).1
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_word_aligned address aligned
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


theorem store4 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : siteWrite (buffers load.actualEntry a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_STORE imm src base 4).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 4
        (value.setWidth (8*4))) := by
  have grant := entry.stores s frame _ 4 scope
  have unm := grant.unmasked
  have writes := virtual_write4 entry frame _ scope align (value.setWidth (8*4))
  have access :
      (vmem_write base (sign_extend imm) 4 (value.setWidth (8*4)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 4 (value.setWidth (8*4))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (4 : Nat)) * 8 - 1).toNat 0).setWidth (8*4) =
      value.setWidth (8*4) := by
    change (value.extractLsb' 0 32).setWidth 32 = value.setWidth 32
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

theorem store8 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : siteWrite (buffers load.actualEntry a) (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 8
        (value.setWidth (8*8))) := by
  have grant := entry.stores s frame _ 8 scope
  have unm := grant.unmasked
  have writes := virtual_write8 entry frame _ scope align value
  have access :
      (vmem_write base (sign_extend imm) 8 (value.setWidth (8*8)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 8 (value.setWidth (8*8))) := by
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

end Quic.HeapFree.RISCV64
