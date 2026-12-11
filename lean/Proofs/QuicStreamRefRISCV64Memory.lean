import Expected.QuicStreamRefRISCV64
import Proofs.QuicStreamRefRISCV64
import Proofs.RISCV64WordRAM
import Proofs.QuicRefStreamRVReads

noncomputable section
namespace Quic.StreamRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.RefStream.RISCV64

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem readMapped1 {c : Call} (e : Entry c) {s : RAMMachine} (reg : regidx) (ptr off : Word)
    (source : (rX_bits reg).run s = .ok ptr s)
    (lease : Lease c.map c.initial e.scope (ptr + off) 1)
    (frame : ProtectedFrame e.footprint c.initial s) :
    (vmem_read reg off 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (ptr + off) 1)) s := by
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 lease.scopeRead lease.read
  have unm := e.platform.transformLoad _ _ _ frame.1 lease.unmasked
  exact registerWidth1Read reg source unm status mode atStatus' mprv user
    (e.platform.userMode _ _ _ frame.1 entryMode) ram lease.aligned

theorem readMapped2 {c : Call} (e : Entry c) {s : RAMMachine} (reg : regidx) (ptr off : Word)
    (source : (rX_bits reg).run s = .ok ptr s)
    (lease : Lease c.map c.initial e.scope (ptr + off) 2)
    (frame : ProtectedFrame e.footprint c.initial s) :
    (vmem_read reg off 2 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (ptr + off) 2)) s := by
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 lease.scopeRead lease.read
  have unm := e.platform.transformLoad _ _ _ frame.1 lease.unmasked
  exact registerWidth2Read reg source unm status mode atStatus' mprv user
    (e.platform.userMode _ _ _ frame.1 entryMode) ram lease.aligned

theorem readMapped4 {c : Call} (e : Entry c) {s : RAMMachine} (reg : regidx) (ptr off : Word)
    (source : (rX_bits reg).run s = .ok ptr s)
    (lease : Lease c.map c.initial e.scope (ptr + off) 4)
    (frame : ProtectedFrame e.footprint c.initial s) :
    (vmem_read reg off 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (ptr + off) 4)) s := by
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 lease.scopeRead lease.read
  have unm := e.platform.transformLoad _ _ _ frame.1 lease.unmasked
  exact registerWidth4Read reg source unm status mode atStatus' mprv user
    (e.platform.userMode _ _ _ frame.1 entryMode) ram lease.aligned

theorem readMapped8 {c : Call} (e : Entry c) {s : RAMMachine} (reg : regidx) (ptr off : Word)
    (source : (rX_bits reg).run s = .ok ptr s)
    (lease : Lease c.map c.initial e.scope (ptr + off) 8)
    (frame : ProtectedFrame e.footprint c.initial s) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (ptr + off) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 lease.scopeRead lease.read
  have unm := e.platform.transformLoad _ _ _ frame.1 lease.unmasked
  exact registerWordRead reg source unm status mode atStatus' mprv user
    (e.platform.userMode _ _ _ frame.1 entryMode) ram lease.aligned

theorem executeLoad (s t : RAMMachine) (src dst : regidx) (imm : BitVec 12) (data : Word)
    (read : (vmem_read src (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s)
    (write : (wX_bits dst data).run s = .ok () t) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have signed : extend_value (k_n := 64) false data = data := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed, run_bind, write]
  rfl

theorem executeUnsignedLoad (s t : RAMMachine) (src dst : regidx) (width : Nat)
    (small : width ≤ LeanRV64D.Functions.xlen_bytes) (data : BitVec (8 * width))
    (read : (vmem_read src 0 width (.Load .Data) false false false).run s = .ok (.Ok data) s)
    (write : (wX_bits dst (data.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD 0 src dst true width).run s = .ok (.Retire_Success ()) t := by
  have h : ((PreSail.assert (width ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    simp [PreSail.assert, small, run_pure]
  simp only [execute_LOAD, run_bind, h]
  erw [read]
  simp only
  change (wX_bits _ (data.zeroExtend 64) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [run_bind, write]
  rfl

private theorem executeStore (s t : RAMMachine) (src dst : regidx) (imm : BitVec 12) (data : Word)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write dst (sign_extend (m := 64) imm) 8 data (.Store .Data)
      false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem storeMapped {c : Call} (e : Entry c) (s : RAMMachine) (src base : regidx)
    (imm : BitVec 12) (ptr physical data : Word)
    (pointer : (rX_bits base).run s = .ok ptr s)
    (source : (rX_bits src).run s = .ok data s)
    (lease : OrdinaryWordWrite c.initial (ptr + sign_extend (m := 64) imm) physical)
    (aligned : (ptr + sign_extend (m := 64) imm).toNat % 8 = 0)
    (frame : ProtectedFrame e.footprint c.initial s) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) (patchWord s physical data) := by
  have writable := e.wordPlatform.transport _ _ _ _ frame lease
  have unm := writable.unmasked
  have writes := virtualWordWrite writable aligned data
  have access : (vmem_write base (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    simp only [EStateM.run] at pointer unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact executeStore s _ src base imm data source access

theorem patchRegs (m : RAMMachine) (p w : Word) : (patchWord m p w).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih]; rfl

def sitePC (c : Call) (off : Nat) : Word := c.base + BitVec.ofNat 64 off

def stage (c : Call) (s : RAMMachine) (next : Nat) : RAMMachine := put s .nextPC (sitePC c next)
def go (s : RAMMachine) (address : Word) : RAMMachine := put s .PC address

set_option maxHeartbeats 5500000 in
theorem retireAt {c : Call} (e : Entry c) {s u : RAMMachine} (off width : Nat) (inImage : off ∈ offsets)
    (widthAt : width = if isRVC (half off) then 2 else 4)
    (frame : ProtectedFrame e.footprint c.initial s)
    (pc : s.regs.get? .PC = some (sitePC c off)) (next : Word)
    (effect : (executeSite (site off)).run (stage c s (off + width)) = .ok (.Retire_Success ()) u)
    (target : u.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (go u next) := by
  have alignment := e.codeAligned off inImage
  obtain ⟨code32, codeLow, codeHigh⟩ := e.codeScope off inImage
  have fetched := fetch_from_initial_frame e.platform frame _ _ _ code32 codeLow codeHigh
    (e.code off inImage) e.misa pc alignment
  have decoded := decode_linked s off inImage (zca_of_frame frame e.misa)
    (landing_disabled_of_frame frame e.misa e.supervisor e.machine e.privilege)
  have atStage : stage c s (off + width) = put s .nextPC (sitePC c off + BitVec.ofNat 64 width) := by
    unfold stage sitePC
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [atStage] at effect
  by_cases shortened : isRVC (half off) = true
  · simp only [shortened, if_true] at fetched decoded widthAt
    rw [widthAt] at effect
    exact retire_compressed executeSite _ _ _ _ pc fetched decoded effect target
  · simp only [show isRVC (half off) = false by simpa using shortened, Bool.false_eq_true, if_false]
      at fetched decoded widthAt
    rw [widthAt] at effect
    exact retire_base executeSite _ _ _ _ pc fetched decoded effect target

end Quic.StreamRef.RISCV64
