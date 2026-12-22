import Proofs.QuicDeriveKeysRISCV64Push

noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {off n src dst lhs rhs : Nat} {v x y d : Address} {imm : BitVec 12}


open Sail.ConcurrencyInterfaceV1.PreSail

theorem virtual_write4 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : Frame m s (writes p m))
    (address : Address) (scope : writeAt m address 4)
    (aligned : address.toNat % 4 = 0) (value : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (p.physical address) 4 value) := by
  have ram := entry.stores s frame address 4 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, user, selected⟩ := entry.readProfile s frame
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User user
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

theorem store4 {m : RAMMachine}
    (entry : Entry p base m perm) (frame : Frame m s (writes p m))
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : writeAt m (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_STORE imm src base 4).run s =
      .ok (.Retire_Success ()) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 4
        (value.setWidth (8*4))) := by
  have grant := entry.stores s frame _ 4 scope
  have unm := grant.unmasked
  have writes := virtual_write4 entry frame _ scope align (value.setWidth 32)
  have access :
      (vmem_write base (sign_extend imm) 4 (value.setWidth (8*4)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (p.physical (pointer+sign_extend (m := 64) imm)) 4 (value.setWidth (8*4))) := by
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

theorem At.store4 (h : At p base s t off) (e : Entry p base s perm)
    (ptr : HasWord t lhs x) (val : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (imm : BitVec 12) (site : Certified off n (.STORE (imm,rx rhs,rx lhs,4)))
    (addr : x + sign_extend (m:=64) imm = d) (ok : writeAt s d 4) (al : d.toNat % 4 = 0) :
    let u := RISCV64.store p t (offset base (off+n)) d 4 (y.setWidth (8 * 4))
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+n) := by
  subst d
  apply h.store e site ok
  exact RISCV64.store4 e (stageFrame h _) imm _ _ x y
    (stage_reads _ _ _ kl ptr) (stage_reads _ _ _ kr val) ok al


theorem At.upper (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (1,rx 11,.AUIPC))) :
    let u := set t (offset base (off+4)) 11 (offset base off + 4096)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 1 (rx 11) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl

end Quic.DeriveKeys.RISCV64
