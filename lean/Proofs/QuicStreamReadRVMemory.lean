import Proofs.QuicStreamReadRVSteps

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem loadWordStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i n : Nat) (site : i ∈ offsets)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (loc pointer : Baseline.Address)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (scope : ReadScope (key l s) loc 8)
    (align : loc.toNat % 8 = 0)
    (dec : decodedAt i = (n,.LOAD (imm,src,dst,false,8)))
    (ptr : (rX_bits src).run m = .ok pointer m)
    (stPtr : (rX_bits src).run (staged l.actualEntry m i n) =
      .ok pointer (staged l.actualEntry m i n))
    (val : RegisterType reg)
    (putVal : (wX_bits dst (mappedBytes (view s m) loc 8)).run (staged l.actualEntry m i n) =
      .ok () (put (staged l.actualEntry m i n) reg val)) :
    Executes l.actualEntry [readAt l.actualEntry i n loc] m
      (retired (put (staged l.actualEntry m i n) reg val) (address l.actualEntry (i+n))) := by
  let q := staged l.actualEntry m i n
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  obtain ⟨status, mstatus, mprv⟩ := e.mstatus
  obtain ⟨mode, transMode⟩ := e.mode q fq.1
  have atStatus : q.regs.get? .mstatus = some status :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans mstatus
  have atUser : q.regs.get? .cur_privilege = some .User :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans e.user
  obtain ⟨ram, unm⟩ := e.readGrant q fq loc 8 scope
  rw [← addrEq] at ram unm align
  have read := registerWordRead src stPtr unm status mode atStatus mprv atUser transMode ram align
  rw [addrEq] at read
  change _ = EStateM.Result.ok (Sail.Ok (mappedBytes (view s m) loc 8)) q at read
  have effect : (scalar (.LOAD (imm,src,dst,false,8))).run q =
      .ok (.Retire_Success ()) (put q reg val) := by
    have widthCheck : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    change (execute_LOAD imm src dst false 8).run q = _
    simp only [execute_LOAD, run_bind, widthCheck]
    erw [read]
    change (wX_bits dst (extend_value false (mappedBytes (view s m) loc 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run q = _
    rw [show ∀ x : Baseline.Address, extend_value false x = x from
      fun x => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
    have written : (wX_bits dst (mappedBytes (view s m) loc 8)).run q =
        .ok () (put q reg val) := putVal
    simp only [run_bind, written, run_pure, RETIRE_SUCCESS]
  have obs : (observed (fetchWidth i n) (.LOAD (imm,src,dst,false,8))).run m =
      .ok (readAt l.actualEntry i n loc) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact step_one e fr i n site even pc _ dec _ _ obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem loadByteStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i n : Nat) (site : i ∈ offsets)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (loc pointer : Baseline.Address)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (scope : ReadScope (key l s) loc 1)
    (dec : decodedAt i = (n,.LOAD (imm,src,dst,true,1)))
    (ptr : (rX_bits src).run m = .ok pointer m)
    (stPtr : (rX_bits src).run (staged l.actualEntry m i n) =
      .ok pointer (staged l.actualEntry m i n))
    (val : RegisterType reg)
    (putVal : (wX_bits dst ((mappedBytes (view s m) loc 1).setWidth 64)).run (staged l.actualEntry m i n) =
      .ok () (put (staged l.actualEntry m i n) reg val)) :
    Executes l.actualEntry [readAt l.actualEntry i n loc 1] m
      (retired (put (staged l.actualEntry m i n) reg val) (address l.actualEntry (i+n))) := by
  let q := staged l.actualEntry m i n
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  obtain ⟨status, mstatus, mprv⟩ := e.mstatus
  obtain ⟨mode, transMode⟩ := e.mode q fq.1
  have atStatus : q.regs.get? .mstatus = some status :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans mstatus
  have atUser : q.regs.get? .cur_privilege = some .User :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans e.user
  obtain ⟨ram, unm⟩ := e.readGrant q fq loc 1 scope
  rw [← addrEq] at ram unm
  have read := registerWidth1Read src stPtr unm status mode atStatus mprv atUser transMode ram (by omega)
  rw [addrEq] at read
  change _ = EStateM.Result.ok (Sail.Ok (mappedBytes (view s m) loc 1)) q at read
  have effect : (scalar (.LOAD (imm,src,dst,true,1))).run q =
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
  have obs : (observed (fetchWidth i n) (.LOAD (imm,src,dst,true,1))).run m =
      .ok (readAt l.actualEntry i n loc 1) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact step_one e fr i n site even pc _ dec _ _ obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem byteStoreEffect (s t : RAMMachine) (dst src : regidx) (imm : BitVec 12) (data : Word)
    (source : (rX_bits src).run s = .ok data s)
    (write : (vmem_write dst (sign_extend (m := 64) imm) 1 (data.setWidth 8)
      (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 7 0).setWidth 8 = data.setWidth 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    all_goals simp
  simp only [execute_STORE, run_bind, run_pure, checked, source]
  erw [low, write]
  rfl

theorem storeByteStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) (i n : Nat) (site : i ∈ offsets)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (dst src : regidx) (imm : BitVec 12) (loc pointer data : Word)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (whereDst : (destinationRegion (key l s)).Contains loc)
    (dec : decodedAt i = (n,.STORE (imm,src,dst,1)))
    (ptr : (rX_bits dst).run m = .ok pointer m)
    (stPtr : (rX_bits dst).run (staged l.actualEntry m i n) =
      .ok pointer (staged l.actualEntry m i n))
    (stSrc : (rX_bits src).run (staged l.actualEntry m i n) =
      .ok data (staged l.actualEntry m i n)) :
    Executes l.actualEntry [writeAt l.actualEntry i n loc] m
      (retired (patchRAM (staged l.actualEntry m i n) (s.physicalAt loc) (data.setWidth 8))
        (address l.actualEntry (i+n))) := by
  let q := staged l.actualEntry m i n
  have fq : ProtectedFrame s.footprint s.machine q := afterStaging fr
  have grant := e.byteGrant q fq loc whereDst
  rw [← addrEq] at grant
  have writes := registerByteWrite dst stPtr grant (data.setWidth 8)
  rw [addrEq] at writes
  have rule := byteStoreEffect q _ dst src imm data stSrc writes
  have obs : (observed (fetchWidth i n) (.STORE (imm,src,dst,1))).run m =
      .ok (writeAt l.actualEntry i n loc) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact step_one e fr i n site even pc _ dec _ _ obs rule (read_put m .nextPC _)

theorem liveByte_stable {s : Guest} {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m)
    {a : Word} (protect : s.footprint (s.physicalAt a).toNat) :
    liveByte s m a = liveByte s s.machine a := by
  unfold liveByte
  rw [← fr.2 _ protect]

theorem afterByteWrite {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ProtectedFrame s.footprint s.machine m) {loc : Word} (byte : Byte)
    (dst : (destinationRegion (key l s)).Contains loc) :
    ProtectedFrame s.footprint s.machine (patchRAM m (s.physicalAt loc) byte) := by
  refine ⟨fr.1, ?_⟩
  intro i held
  have apart : i ≠ (s.physicalAt loc).toNat := fun eq => e.writeUnprotected loc dst (eq ▸ held)
  rw [patchRAM_outside _ _ _ _ apart]
  exact fr.2 _ held

theorem writeMappedOutside {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    {loc a : Word} (byte : Byte) (dst : (destinationRegion (key l s)).Contains loc) (apart : a ≠ loc) :
    liveByte s (patchRAM m (s.physicalAt loc) byte) a = liveByte s m a := by
  have away : (s.physicalAt a).toNat ≠ (s.physicalAt loc).toNat := fun eq =>
    apart (e.noSynonym loc dst a (BitVec.eq_of_toNat_eq eq.symm)).symm
  unfold liveByte
  rw [patchRAM_outside _ _ _ _ away]

theorem writeMappedByte (s : Guest) (m : RAMMachine) (a : Word) (byte : Byte) :
    liveByte s (patchRAM m (s.physicalAt a) byte) a = byte := by
  unfold liveByte
  rw [patchRAM_at]
  rfl

end Quic.StreamRead.RISCV64
