import Expected.QuicHeapRoomRV
import Proofs.QuicHeapRoomContract
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.HeapRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00056603).run s = .ok (.LOAD (0, r 10, r 12, true, 4)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4685).run s = .ok (.C_LI (1, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00c696b3).run s = .ok (.RTYPE (r 12, r 13, r 13, .SLL)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x16c1).run s = .ok (.C_ADDI (-16, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe194).run s = .ok (.C_SD (0, cr 3, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode14 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 11) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
private theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address)
    (source : s.regs.get? .x13 = some data) :
    (execute_STORE 0 (r 13) (r 11) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 11)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have rd : (rX_bits (r 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 11#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access



private def advance (s : RAMMachine) (pc : Address) (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg value) .PC pc


private def power (p : CallState) : Address := (1 : Address) <<< p.order.toNat
private def value (p : CallState) : Address := power p - 16
private def call1 (p : CallState) := advance p.entry (p.pc + 4) .x12 (p.order.zeroExtend 64)
private def call2 (p : CallState) := advance (call1 p) (p.pc + 6) .x13 1
private def call3 (p : CallState) := advance (call2 p) (p.pc + 10) .x13 (power p)
private def call4 (p : CallState) := advance (call3 p) (p.pc + 12) .x13 (value p)
private def call5 (p : CallState) := put (patchWord
  (put (call4 p) .nextPC (p.pc + 14)) p.physical (value p)) .PC (p.pc + 14)
private def call6 (p : CallState) := advance (call5 p) (p.pc + 16) .x10 0
private def call7 (p : CallState) := put (put (put (call6 p) .nextPC (p.pc + 18))
  .nextPC p.target) .PC p.target

private theorem frame_advance (footprint : Nat → Prop) (s : RAMMachine) (pc : Address)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s pc reg v) := by
  unfold advance
  exact frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_trans (frame_put footprint _ reg v scratch)
      (frame_put footprint _ .PC pc (by simp [ScratchRegister])))

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (pc : Address) :
    ProtectedFrame c.footprint c.p.entry (put s .nextPC pc) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frame1 (c : Context) : ProtectedFrame c.footprint c.p.entry (call1 c.p) :=
  frame_advance _ _ _ _ _ (by simp [ScratchRegister])

private theorem frame2 (c : Context) : ProtectedFrame c.footprint c.p.entry (call2 c.p) :=
  frame_trans (frame1 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame3 (c : Context) : ProtectedFrame c.footprint c.p.entry (call3 c.p) :=
  frame_trans (frame2 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame4 (c : Context) : ProtectedFrame c.footprint c.p.entry (call4 c.p) :=
  frame_trans (frame3 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame5 (c : Context) : ProtectedFrame c.footprint c.p.entry (call5 c.p) := by
  unfold call5
  exact frame_trans (frameStage c (frame4 c) _)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame6 (c : Context) : ProtectedFrame c.footprint c.p.entry (call6 c.p) :=
  frame_trans (frame5 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem fetch_at (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
      else .F_Base (imageHalf (i+2) ++ imageHalf i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem readOrder (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits (r 10)).run s = .ok c.p.orderPtr s) :
    (vmem_read (r 10) 0 4 (.Load .Data) false false false).run s =
      .ok (.Ok c.p.order) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have mem := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.loadScope c.load
  have unm := c.platform.transformLoad _ _ _ frame.1 c.unmasked
  have read := registerWidth4Read (r 10) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using mem)
    (by simpa using c.inputAligned)
  simpa [c.order] using read


private theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have fetched : (fetch ()).run c.p.entry = .ok (.F_Base 0x00056603) c.p.entry := by
    rw [fetch_at c 0 (by decide) (frame_refl _ _) (by simpa using c.pc)]
    rfl
  let staged := put c.p.entry .nextPC (c.p.pc + 4)
  have reg : staged.regs.get? .x10 = some c.p.orderPtr := by
    simp [staged,put,Std.ExtDHashMap.get?_insert,c.orderReg]
  have read : (rX_bits (r 10)).run staged = .ok c.p.orderPtr staged := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x10 _ reg]
  have loaded := readOrder c (frameStage c (frame_refl _ _) _) read
  have step : (execute_LOAD 0 (r 10) (r 12) true 4).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (c.p.order.zeroExtend 64)) := by
    have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
    simp only [execute_LOAD,run_bind,width]
    erw [loaded]
    rfl
  exact retire_base executeSite _ _ _ _ c.pc fetched
    (decode0 _ (landing_disabled c (frame_refl _ _))) (after := put staged .x12 (c.p.order.zeroExtend 64))
    step (by simp [staged,put,Std.ExtDHashMap.get?_insert])

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call1,advance,put,Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_RVC 0x4685) (call1 c.p) := by
    rw [fetch_at c 4 (by decide) (frame1 c) pc]
    rfl
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 4) + 2)
  have next : (c.p.pc + 4) + 2 = c.p.pc + 6 := by bv_omega
  have step := retire_compressed executeSite 0x4685 (.C_LI (1,r 13))
    (c.p.pc + 4) ((c.p.pc + 4) + 2) pc fetched (decode4 _ (zca_of_frame (frame1 c) c.misa))
    (after := put staged .x13 (1)) (by rfl) (by simp [staged,put,Std.ExtDHashMap.get?_insert])
  simpa only [staged,call2,advance,next] using step

private theorem shift_count (n : BitVec 32) (valid : ValidOrder n) :
    (Sail.BitVec.extractLsb (n.zeroExtend 64) 5 0).toNat = n.toNat := by
  change ((n.zeroExtend 64).extractLsb' 0 6).toNat = _
  have small : n.toNat < 2^6 := Nat.lt_of_le_of_lt valid.2 (by decide)
  simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show n.toNat < 2^64 by omega)]

private theorem step3 (c : Context) (valid : ValidOrder c.p.order) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 6) := by
    simp [call2,advance,put,Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call2 c.p) = .ok (.F_Base 0x00c696b3) (call2 c.p) := by
    rw [fetch_at c 6 (by decide) (frame2 c) pc]
    rfl
  let staged := put (call2 c.p) .nextPC ((c.p.pc + 6) + 4)
  have r12 : (rX_bits (r 12)).run staged = .ok (c.p.order.zeroExtend 64) staged := by
    have reg : staged.regs.get? .x12 = some (c.p.order.zeroExtend 64) := by
      simp [staged,call2,call1,advance,put,Std.ExtDHashMap.get?_insert]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x12 _ reg]
  have r13 : (rX_bits (r 13)).run staged = .ok 1 staged := by
    have reg : staged.regs.get? .x13 = some 1 := by
      simp [staged,call2,advance,put,Std.ExtDHashMap.get?_insert]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x13 _ reg]
  have exec : (execute_RTYPE (r 12) (r 13) (r 13) .SLL).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (power c.p)) := by
    simp only [execute_RTYPE,run_bind,r12,r13,run_pure]
    have sh : Sail.shift_bits_left (1#64) (Sail.BitVec.extractLsb (c.p.order.zeroExtend 64) 5 0) =
        power c.p := by
      change 1#64 <<< (Sail.BitVec.extractLsb (c.p.order.zeroExtend 64) 5 0).toNat = _
      rw [shift_count _ valid]
      rfl
    change (match (wX_bits (r 13) (Sail.shift_bits_left (1#64)
      (Sail.BitVec.extractLsb (c.p.order.zeroExtend 64) 5 0))).run staged with
      | .ok _ m' => EStateM.Result.ok RETIRE_SUCCESS m'
      | .error e m' => EStateM.Result.error e m') = _
    rw [sh]
    rfl
  have step := retire_base executeSite 0x00c696b3 (.RTYPE (r 12,r 13,r 13,.SLL))
    _ ((c.p.pc + 6) + 4) pc fetched (decode6 _ (landing_disabled c (frame2 c)))
    (after := put staged .x13 (power c.p)) exec (by simp [staged,put,Std.ExtDHashMap.get?_insert])
  simpa only [staged,call3,advance,show c.p.pc + 6 + 4 = c.p.pc + 10 by bv_omega] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 10) := by
    simp [call3,advance,put,Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_RVC 0x16c1) (call3 c.p) := by
    rw [fetch_at c 10 (by decide) (frame3 c) pc]
    rfl
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 10) + 2)
  have reg : staged.regs.get? .x13 = some (power c.p) := by
    simp [staged,call3,advance,put,Std.ExtDHashMap.get?_insert]
  have read : (rX_bits (r 13)).run staged = .ok (power c.p) staged := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x13 _ reg]
  have exec : (executeSite (.C_ADDI (-16,r 13))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (value c.p)) := by
    simp only [executeSite,execute_ITYPE,run_bind,run_pure,read]
    have sub : power c.p + (-16 : Address) = value c.p := by unfold value; bv_omega
    change (match (wX_bits (r 13) (power c.p + (-16 : Address))).run staged with
      | .ok _ m' => EStateM.Result.ok RETIRE_SUCCESS m'
      | .error e m' => EStateM.Result.error e m') = _
    rw [sub]
    rfl
  have next : (c.p.pc + 10) + 2 = c.p.pc + 12 := by bv_omega
  have step := retire_compressed executeSite 0x16c1 (.C_ADDI (-16,r 13))
    (c.p.pc + 10) ((c.p.pc + 10) + 2) pc fetched
    (decode10 _ (zca_of_frame (frame3 c) c.misa)) exec
    (by simp [staged,put,Std.ExtDHashMap.get?_insert])
  simpa only [staged,call4,advance,next] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 12) := by
    simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call4 c.p) = .ok (.F_RVC 0xe194) (call4 c.p) := by
    rw [fetch_at c 12 (by decide) (frame4 c) pc]
    rfl
  let staged := put (call4 c.p) .nextPC ((c.p.pc + 12) + 2)
  have reg11 : staged.regs.get? .x11 = some (c.p.output) := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have reg13 : staged.regs.get? .x13 = some (value c.p) := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame4 c) ((c.p.pc + 12) + 2)) c.output
  have next : (c.p.pc + 12) + 2 = c.p.pc + 14 := by bv_omega
  have step := retire_compressed executeSite 0xe194 (.C_SD (0, cr 3, cr 5))
    (c.p.pc + 12) ((c.p.pc + 12) + 2) pc fetched (decode12 _ (zca_of_frame (frame4 c) c.misa))
    (after := patchWord staged c.p.physical (value c.p))
    (store64_mapped staged _ _ _ lease c.outputAligned reg11 reg13) (by simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, next] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 14) := by
    simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call5 c.p) = .ok (.F_RVC 0x4501) (call5 c.p) := by
    rw [fetch_at c 14 (by decide) (frame5 c) pc]
    rfl
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 14) + 2)
  have next : (c.p.pc + 14) + 2 = c.p.pc + 16 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 14) ((c.p.pc + 14) + 2) pc fetched (decode14 _ (zca_of_frame (frame5 c) c.misa))
    (after := put staged .x10 (0))
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, next] using step

private theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 16) := by
    simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call6 c.p) = .ok (.F_RVC 0x8082) (call6 c.p) := by
    rw [fetch_at c 16 (by decide) (frame6 c) pc]
    rfl
  let staged := put (call6 c.p) .nextPC ((c.p.pc + 16) + 2)
  have frame : ProtectedFrame c.footprint c.p.entry staged :=
    frameStage c (frame6 c) ((c.p.pc + 16) + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 16) + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : (c.p.pc + 16) + 2 = c.p.pc + 18 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 16) (c.p.target) pc fetched (decode16 _ (zca_of_frame (frame6 c) c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame c.misa) (landing_disabled c frame)) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, advance, next] using step

private theorem retirement_prefixes (c : Context) (valid : ValidOrder c.p.order) :
    (retireSteps 1).run c.p.entry = .ok true (call1 c.p) ∧
    (retireSteps 2).run c.p.entry = .ok true (call2 c.p) ∧
    (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
    (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
    (retireSteps 5).run c.p.entry = .ok true (call5 c.p) ∧
    (retireSteps 6).run c.p.entry = .ok true (call6 c.p) ∧
    (retireSteps 7).run c.p.entry = .ok true (call7 c.p) := by
  simp only [retireSteps, run_bind, step1 c, step2 c, step3 c valid, step4 c,
    step5 c, step6 c, step7 c, run_pure, if_true, and_self]

private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let t := State.mk c (call7 c.p)
  have valid : ValidOrder c.p.order := e.orderValid
  obtain ⟨one, two, three, four, five, six, seven⟩ := retirement_prefixes c valid
  have mem : t.machine.mem = (patchWord s.machine c.p.physical (result (registered.input s))).mem := by
    have arithmetic_eq : value c.p = result (registered.input s) := by
      rw [value,power,room_shift _ valid,c.order]
      rfl
    have eq : t.machine.mem = (patchWord c.p.entry c.p.physical (value c.p)).mem := by
      change (call7 c.p).mem = _
      rfl
    rw [eq, arithmetic_eq, e.initial]
  have zero : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  have atEntry : c.p.pc = load.actualEntry := e.atEntry
  have seen : events s = trace .linuxRV (registered.publicKey load s) := by
    change events s = _
    unfold events
    rw [e.initial]
    simp only [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide, List.map_cons, List.map_nil]
    simp [observedReg, show s.context = c by rfl, zero, one, two, three, four, five, six, c.pc, c.orderReg, c.outputReg, call1, call2, call3, call4, call5, call6,
      advance, put, Std.ExtDHashMap.get?_insert, patchWord, patchRAM,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Registered.trace, registered,
      atEntry, BitVec.add_zero]
  refine ⟨t, ⟨rfl, ?_, seen.symm, by decide +kernel⟩, ?_, ?_, ?_⟩
  · rw [e.initial]
    exact seven
  · refine ⟨mem, ?_, ?_⟩
    · intro a outside
      change t.machine.mem[a]? = s.machine.mem[a]?
      rw [mem]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.machine.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ _ hi
  · constructor
    · simp [registered, t, call7, put, Std.ExtDHashMap.get?_insert, show c.p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at10 at12 at13
      simp [registered, t, call7, call6, call5, call4, call3, call2, call1, advance,
        patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        put, Std.ExtDHashMap.get?_insert, Ne.symm atPC, Ne.symm atNext, Ne.symm at10, Ne.symm at12, Ne.symm at13, e.initial] <;> rfl
  · simp [registered, t, call7, call6, advance, put, Std.ExtDHashMap.get?_insert]

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · exact replay
  · intro load s left right a b h₁ h₂
    cases a with
    | mk ac am =>
      cases b with
      | mk bc bm =>
        cases h₁.1
        cases h₂.1
        cases EStateM.Result.ok.inj (h₁.2.1.symm.trans h₂.2.1) |>.2
        rfl
  · intro load s es t e actual
    obtain ⟨u, proven, _⟩ := replay load s e
    exact actual.2.2.1.trans proven.2.2.1.symm
  · intro load s e
    apply Registered.footprint_from_extents
    rw [show (registered.publicKey load s).entry = load.actualEntry from rfl, ← e.atEntry]
    exact s.context.codeExtent

end Quic.HeapRoom.RISCV64
