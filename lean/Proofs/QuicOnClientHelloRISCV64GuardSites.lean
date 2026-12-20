import Proofs.QuicOnClientHelloRISCV64Epilogue

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst32 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 32).run s = .ok (.C_LI (0,rr 22)) s := by
  change (encdec_compressed_backwards 0x4b01).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst34 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 34).run s = .ok (.C_LI (0,rr 24)) s := by
  change (encdec_compressed_backwards 0x4c01).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst36 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 36).run s = .ok (.BTYPE (1376,rr 10,rr 11,.BLTU)) s := by
  change (encdec_backwards 0x56a5e063).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst40 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 40).run s = .ok (.RTYPE (rr 10,rr 11,rr 12,.SUB)) s := by
  change (encdec_backwards 0x40a58633).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst44 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 44).run s = .ok (.C_LI (2,rr 13)) s := by
  change (encdec_compressed_backwards 0x4689).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst46 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 46).run s = .ok (.BTYPE (1366,rr 13,rr 12,.BLTU)) s := by
  change (encdec_backwards 0x54d66b63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1412 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1412).run s = .ok (.ITYPE (306,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x13200513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1416 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1416).run s = .ok (.C_J 17) s := by
  change (encdec_compressed_backwards 0xa00d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1418 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1418).run s = .ok (.ITYPE (303,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x12f00513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1422).run s = .ok (.C_J 14) s := by
  change (encdec_compressed_backwards 0xa831).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1424 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1424).run s = .ok (.ITYPE (326,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x14600513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1428 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1428).run s = .ok (.C_J 11) s := by
  change (encdec_compressed_backwards 0xa819).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1430 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1430).run s = .ok (.ITYPE (296,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x12800513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1434 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1434).run s = .ok (.C_J 8) s := by
  change (encdec_compressed_backwards 0xa801).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1436 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1436).run s = .ok (.ITYPE (376,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x17800513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1440 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1440).run s = .ok (.C_J 5) s := by
  change (encdec_compressed_backwards 0xa029).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1442 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1442).run s = .ok (.C_LI (10,rr 10)) s := by
  change (encdec_compressed_backwards 0x4529).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1444 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1444).run s = .ok (.C_J 3) s := by
  change (encdec_compressed_backwards 0xa019).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1446 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1446).run s = .ok (.ITYPE (365,rr 0,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x16d00513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Sail.ConcurrencyInterfaceV1.PreSail

theorem load_byte {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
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
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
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
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ allow
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  subst dest
  exact load_byte entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem virtual_write1 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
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
    (entry : Loaded load a) (frame : CallFrame a s)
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
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 1))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 1) (align : dest.toNat % 1 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 1 (value.setWidth (8*1))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dec dest 1 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have ex := store1 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x - y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem bltu_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BLTU).run s = .ok (.Retire_Success ())
      (if decide (lhs.toNat < rhs.toNat) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = _
    simp
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE,run_bind,left,right,cmd,h,run_pure,run_read s .PC pc atPC,
      dest,jump,RETIRE_SUCCESS]

theorem one_bltu {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), .BLTU))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if decide (x.toNat < y.toNat) then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if decide (x.toNat < y.toNat) then target else off + instructionWidth off
    Runs a [observe (address load.actualEntry off) off s] s t ∧ At (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have compressed := (entry.controls st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := bltu_effect st _ _ _ _ imm _ _ pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : decide (x.toNat < y.toNat)
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site dec _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site dec (by unfold executeLeaf; rw [encoding]; exact effect)

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

end Quic.OnClientHello.RISCV64
