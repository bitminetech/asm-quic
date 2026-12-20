import Proofs.QuicAppFramesWire
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64Admission

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFrame.Registered (ByteWrite)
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

theorem load_byte {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : ValidReg rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 1)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 1 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 1).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 1).zeroExtend 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.reads s frame.platform _ 1 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 1 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame.platform.regs
  have user := (entry.controls s frame).1
  have access := registerWidth1Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 8, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem one_load1 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 1))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 1)
    (allow : duringCall (xreg dst) ∨ a.initial.regs.get? (xreg dst) =
      some (word dst ((mappedBytes (mapping a s) dest 1).zeroExtend 64))) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 1).zeroExtend 64)
    Runs a [observe (address load.actualEntry off) off s] s next ∧
      At (origin := origin) (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ allow
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  subst dest
  exact load_byte entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem virtual_write1 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (address : Address) (scope : canWrite (buffers a) address 1)
    (aligned : address.toNat % 1 = 0) (value : BitVec 8) :
    (vmem_write_addr (.Virtaddr address) 1 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (a.physical address) 1 value) := by
  have ram := entry.stores s frame.platform address 1 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := entry.translation s frame.platform.regs
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (entry.controls s frame).1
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

theorem store1 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s origin)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite (buffers a) (pointer+sign_extend (m := 64) imm) 1)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 1 = 0) :
    (execute_STORE imm src base 1).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 1
        (value.setWidth (8*1))) := by
  have grant := entry.stores s frame.platform _ 1 scope
  have unm := grant.unmasked
  have writes := virtual_write1 entry frame _ scope align (value.setWidth 8)
  have access :
      (vmem_write base (sign_extend imm) 1 (value.setWidth (8*1)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 1 (value.setWidth (8*1))) := by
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

theorem one_store1 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 1))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 1) (align : dest.toNat % 1 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 1 (value.setWidth (8*1))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dec dest 1 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have ex := store1 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem ori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact ori _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem byteWrite (e : Loaded l a) (u : RAMMachine) {v : Address} (ok : canWrite a.b v 1)
    (value : BitVec 8) :
    ByteWrite (bytes a u) (bytes a (patch u (a.physical v) 1 value)) v (UInt8.ofBitVec value) := by
  intro q
  rw [store_bytes e (n := 1) (v := v) (s := u) v.isLt ok value]
  unfold Quic.HeapAlloc.Write.apply
  dsimp only
  by_cases same : q = v
  · subst q
    rw [if_pos (by omega),if_pos rfl,Nat.sub_self,toLE_shift 1 8 value 0 (by decide)]
    simp
  · have neq : q.toNat ≠ v.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    rw [if_neg (by omega),if_neg same]

end Quic.AppFrames.RISCV64
