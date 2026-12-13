import Proofs.QuicCrxCompactRISCV64Scalar
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem storeWord (s t : RAMMachine) (imm : BitVec 12) (base src : regidx) (data : BitVec 64)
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

theorem accessWord {s : RAMMachine} {pointer off physical : Word}
    (base : regidx) (value : Word) (rp : (rX_bits base).run s = .ok pointer s)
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


theorem regsPatch (m : RAMMachine) (p v : Word) :
    (patchWord m p v).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m with
  | nil => rfl
  | cons i is ih => exact (ih _).trans rfl

theorem loadWordStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ offsets)
    (pc : At l.actualEntry m i)
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (loc pointer : Word)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (which : MetadataWord (key l s) loc)
    (dec : decodedAt i = .LOAD (imm,src,dst,false,8))
    (ptr : (rX_bits src).run m = .ok pointer m)
    (stPtr : (rX_bits src).run (staged l.actualEntry m i) =
      .ok pointer (staged l.actualEntry m i))
    (val : RegisterType reg)
    (putVal : (wX_bits dst (mappedBytes (view s m) loc 8)).run (staged l.actualEntry m i) =
      .ok () (put (staged l.actualEntry m i) reg val)) :
    Executes l s [readAt l.actualEntry i loc 8] m
      (retired (put (staged l.actualEntry m i) reg val) (offset l.actualEntry (i+4))) := by
  let q := staged l.actualEntry m i
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  obtain ⟨status, mstatus, mprv⟩ := entry.1.mstatus
  obtain ⟨mode, transMode⟩ := entry.1.mode q fq.1
  have atStatus : q.regs.get? .mstatus = some status :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans mstatus
  have atUser : q.regs.get? .cur_privilege = some .User :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans entry.1.user
  obtain ⟨ram, unm⟩ := entry.1.readGrant q fq loc 8 (.inl ⟨rfl, which⟩)
  have align := which.1
  rw [← addrEq] at ram unm align
  have read := registerWordRead src stPtr unm status mode atStatus mprv atUser transMode ram align
  rw [addrEq] at read
  change _ = EStateM.Result.ok (Sail.Ok (mappedBytes (view s m) loc 8)) q at read
  have effect : (execute (.LOAD (imm,src,dst,false,8))).run q =
      .ok (.Retire_Success ()) (put q reg val) := by
    have widthCheck : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    change (execute_LOAD imm src dst false 8).run q = _
    simp only [execute_LOAD, run_bind, widthCheck]
    erw [read]
    change (wX_bits dst (extend_value false (mappedBytes (view s m) loc 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run q = _
    rw [show ∀ x : Word, extend_value false x = x from
      fun x => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
    have written : (wX_bits dst (mappedBytes (view s m) loc 8)).run q =
        .ok () (put q reg val) := putVal
    simp only [run_bind, written, run_pure, RETIRE_SUCCESS]
  have obs : (observe (.LOAD (imm,src,dst,false,8))).run m =
      .ok (readAt l.actualEntry i loc 8) m := by
    have readPC : (get_arch_pc ()).run m = .ok (offset l.actualEntry i) m := run_read _ _ _ pc
    simp only [observe, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact stepOne entry fr i site pc _ dec _ _ obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem loadByteStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ offsets)
    (pc : At l.actualEntry m i)
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (loc pointer : Word)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (which : (blockLoan (key l s)).Contains loc)
    (dec : decodedAt i = .LOAD (imm,src,dst,true,1))
    (ptr : (rX_bits src).run m = .ok pointer m)
    (stPtr : (rX_bits src).run (staged l.actualEntry m i) =
      .ok pointer (staged l.actualEntry m i))
    (val : RegisterType reg)
    (putVal : (wX_bits dst ((mappedBytes (view s m) loc 1).setWidth 64)).run (staged l.actualEntry m i) =
      .ok () (put (staged l.actualEntry m i) reg val)) :
    Executes l s [readAt l.actualEntry i loc 1] m
      (retired (put (staged l.actualEntry m i) reg val) (offset l.actualEntry (i+4))) := by
  let q := staged l.actualEntry m i
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  obtain ⟨status, mstatus, mprv⟩ := entry.1.mstatus
  obtain ⟨mode, transMode⟩ := entry.1.mode q fq.1
  have atStatus : q.regs.get? .mstatus = some status :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans mstatus
  have atUser : q.regs.get? .cur_privilege = some .User :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans entry.1.user
  obtain ⟨ram, unm⟩ := entry.1.readGrant q fq loc 1 (.inr ⟨rfl, which⟩)
  rw [← addrEq] at ram unm
  have read := registerWidth1Read src stPtr unm status mode atStatus mprv atUser transMode ram (by omega)
  rw [addrEq] at read
  change _ = EStateM.Result.ok (Sail.Ok (mappedBytes (view s m) loc 1)) q at read
  have effect : (execute (.LOAD (imm,src,dst,true,1))).run q =
      .ok (.Retire_Success ()) (put q reg val) := by
    have widthCheck : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    change (execute_LOAD imm src dst true 1).run q = _
    simp only [execute_LOAD, run_bind, widthCheck]
    erw [read]
    change (wX_bits dst (extend_value true (mappedBytes (view s m) loc 1)) >>=
      fun _ => pure RETIRE_SUCCESS).run q = _
    rw [show ∀ x : BitVec 8, extend_value true x = x.setWidth 64 from
      fun _ => rfl]
    have written : (wX_bits dst ((mappedBytes (view s m) loc 1).setWidth 64)).run q =
        .ok () (put q reg val) := putVal
    simp only [run_bind, written, run_pure, RETIRE_SUCCESS]
  have obs : (observe (.LOAD (imm,src,dst,true,1))).run m =
      .ok (readAt l.actualEntry i loc 1) m := by
    have readPC : (get_arch_pc ()).run m = .ok (offset l.actualEntry i) m := run_read _ _ _ pc
    simp only [observe, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact stepOne entry fr i site pc _ dec _ _ obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem storeStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ offsets)
    (pc : At l.actualEntry m i)
    (src dest : regidx) (imm : BitVec 12) (loc pointer val : Word)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (which : MetadataWord (key l s) loc)
    (dec : decodedAt i = .STORE (imm,src,dest,8))
    (ptr : (rX_bits dest).run m = .ok pointer m)
    (stPtr : (rX_bits dest).run (staged l.actualEntry m i) =
      .ok pointer (staged l.actualEntry m i))
    (stValue : (rX_bits src).run (staged l.actualEntry m i) =
      .ok val (staged l.actualEntry m i)) :
    Executes l s [writeAt l.actualEntry i loc 8] m
      (retired (patchWord (staged l.actualEntry m i) (s.physicalAt loc) val)
        (offset l.actualEntry (i+4))) := by
  let q := staged l.actualEntry m i
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  have lease : OrdinaryWordWrite q loc (s.physicalAt loc) := entry.1.wordGrant q fq loc which
  have align : loc.toNat % 8 = 0 := which.1
  have leaseAt : OrdinaryWordWrite q (pointer + sign_extend (m := 64) imm) (s.physicalAt loc) := by
    rwa [addrEq]
  rw [← addrEq] at align
  have effect : (execute (.STORE (imm,src,dest,8))).run q =
      .ok (.Retire_Success ()) (patchWord q (s.physicalAt loc) val) :=
    storeWord _ _ imm dest src val stValue (accessWord dest val stPtr leaseAt align)
  have obs : (observe (.STORE (imm,src,dest,8))).run m =
      .ok (writeAt l.actualEntry i loc 8) m := by
    have readPC : (get_arch_pc ()).run m = .ok (offset l.actualEntry i) m := run_read _ _ _ pc
    simp only [observe, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact stepOne entry fr i site pc _ dec _ _ obs effect
    (by rw [regsPatch]; exact read_put _ _ _)


/-- Changing the stored data register cannot change the observed store address. -/
theorem storeObserverDistinct (m : RAMMachine) (first second : Word) :
    let a := put (put (put m .PC 0x4000) .x16 0x8000) .x5 first
    let b := put (put (put m .PC 0x4000) .x16 0x8000) .x5 second
    (observe (.STORE (16, r 5, r 16, 8))).run a = .ok (writeAt 0x4000 0 0x8010 8) a ∧
    (observe (.STORE (16, r 5, r 16, 8))).run b = .ok (writeAt 0x4000 0 0x8010 8) b := by
  have observed (value : Word) :
      let q := put (put (put m .PC 0x4000) .x16 0x8000) .x5 value
      (observe (.STORE (16, r 5, r 16, 8))).run q = .ok (writeAt 0x4000 0 0x8010 8) q := by
    let q := put (put (put m .PC 0x4000) .x16 0x8000) .x5 value
    have pc : q.regs.get? .PC = some (0x4000 : Word) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    have base : q.regs.get? .x16 = some (0x8000 : Word) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have a : (get_arch_pc ()).run q = .ok 0x4000 q := run_read _ _ _ pc
    have b := read16 base
    change (observe (.STORE (16, r 5, r 16, 8))).run q = _
    simp only [observe, run_bind, a, b, run_pure]
    rfl
  exact ⟨observed first, observed second⟩

end Quic.CrxCompact.RISCV64
