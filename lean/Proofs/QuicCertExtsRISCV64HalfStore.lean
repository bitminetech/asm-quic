import Proofs.QuicCertExtsRISCV64After

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Sail.ConcurrencyInterfaceV1.PreSail

theorem virtual_write2 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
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
  have align := Quic.CertAlg.RISCV64.read_width2_aligned address aligned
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
    (entry : Loaded load a) (frame : CallFrame a s)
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
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 2))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 2) (align : dest.toNat % 2 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 2 (value.setWidth (8*2))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dest 2 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have ex := store2 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex


theorem putHalf (e : Loaded load a) {v : Address} {i k off : Nat}
    (cell : RowCell .linuxRV a.b v i) (small : k < 2^16) (f : Framed a s)
    (frame : CallFrame a t)
    (store : t = storeStep load.actualEntry off s (a.physical v) 2 ((BitVec.ofNat 64 k).setWidth 16)) :
    Framed a t ∧ bytes a t = (Write.mk i 2 k).apply (bytes a s) := by
  have ok : canWrite a.b v 2 := ⟨.inr (.inl rfl),cell.aligned,.inr cell.scratch⟩
  have fit : v.toNat+2 ≤ 2^64 := subvalid e.geometry.scratch cell.scratch
  have eq : bytes a t = (Write.mk i 2 k).apply (bytes a s) := by
    rw [store]
    have run := store_bytes (s := stage load.actualEntry off s) e fit ok ((BitVec.ofNat 64 k).setWidth 16)
    have val : ((BitVec.ofNat 64 k).setWidth 16).toNat = k := by
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
        Nat.mod_eq_of_lt small]
    rw [val,cell.offset] at run
    exact run
  refine ⟨⟨frame,?_⟩,eq⟩
  intro x away
  rw [eq, ← f.2 _ away]
  unfold Write.apply
  dsimp only
  rw [if_neg]
  intro hit
  rw [← cell.offset] at hit
  exact away.2 (submem cell.scratch hit)

end Quic.CertExts.RISCV64
