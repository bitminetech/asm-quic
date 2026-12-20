import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open Sail.ConcurrencyInterfaceV1.PreSail
variable {origin : RAMMachine}

theorem read_width2_aligned (address : Address) (aligned : address.toNat % 2 = 0) :
    is_aligned_vaddr (.Virtaddr address) 2 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 2 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 2 = Int.ofNat (address.toNat % 2) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 2)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

theorem load_u32 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : ValidReg rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 4).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 4).zeroExtend 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.reads s frame.platform _ 4 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 4 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame.platform.regs
  have user := (entry.controls s frame).1
  have access := registerWidth4Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 32, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem one_load4 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 4))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 4)
    (allow : duringCall (xreg dst) ∨ a.initial.regs.get? (xreg dst) =
      some (word dst ((mappedBytes (mapping a s) dest 4).zeroExtend 64))) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 4).zeroExtend 64)
    Runs a [observe (address load.actualEntry off) off s] s next ∧
      At (origin := origin) (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ allow
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  subst dest
  exact load_u32 entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem virtual_write2 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (address : Address) (scope : canWrite (buffers a) address 2)
    (aligned : address.toNat % 2 = 0) (value : BitVec 16) :
    (vmem_write_addr (.Virtaddr address) 2 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (a.physical address) 2 value) := by
  have ram := entry.stores s frame.platform address 2 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := entry.translation s frame.platform.regs
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (entry.controls s frame).1
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_width2_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 15 0 = value := by
    change value.extractLsb' 0 16 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem store2 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite (buffers a) (pointer+sign_extend (m := 64) imm) 2)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 2 = 0) :
    (execute_STORE imm src base 2).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 2
        (value.setWidth (8*2))) := by
  have grant := entry.stores s frame.platform _ 2 scope
  have unm := grant.unmasked
  have writes := virtual_write2 entry frame _ scope align (value.setWidth 16)
  have access :
      (vmem_write base (sign_extend imm) 2 (value.setWidth (8*2)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 2 (value.setWidth (8*2))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (2 : Nat)) * 8 - 1).toNat 0).setWidth (8*2) =
      value.setWidth (8*2) := by
    change (value.extractLsb' 0 16).setWidth 16 = value.setWidth 16
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

theorem one_store2 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 2))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 2) (align : dest.toNat % 2 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 2 (value.setWidth (8*2))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dec dest 2 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have ex := store2 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem virtual_write4 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (address : Address) (scope : canWrite (buffers a) address 4)
    (aligned : address.toNat % 4 = 0) (value : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (a.physical address) 4 value) := by
  have ram := entry.stores s frame.platform address 4 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := entry.translation s frame.platform.regs
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (entry.controls s frame).1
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

theorem store4 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite (buffers a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_STORE imm src base 4).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 4
        (value.setWidth (8*4))) := by
  have grant := entry.stores s frame.platform _ 4 scope
  have unm := grant.unmasked
  have writes := virtual_write4 entry frame _ scope align (value.setWidth 32)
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

theorem one_store4 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 4))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 4) (align : dest.toNat % 4 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 4 (value.setWidth (8*4))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dec dest 4 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have ex := store4 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

end Quic.StreamFrame.RISCV64
