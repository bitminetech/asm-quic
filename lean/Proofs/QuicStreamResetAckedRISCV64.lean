import Proofs.RISCV64ResidentWord
import Requirements.QuicStreamResetAckedRISCV64Equal
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.StreamResetAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode_load (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00053283).run s = .ok (.LOAD (0, r 10, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_or (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0402e293).run s = .ok (.ITYPE (64, r 5, r 5, .ORI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_store (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00553023).run s = .ok (.STORE (0, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_zero (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode_return (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

/-- Sail expands these decoded compressed instructions to the integer
handlers used by the restricted dispatcher. -/
theorem compressed_expansion :
    execute_C_LI 0 (r 10) = .ExecuteAs (.ITYPE (0, r 0, r 10, .ADDI)) ∧
    execute_C_JR (r 1) = .ExecuteAs (.JALR (0, r 1, r 0)) := ⟨rfl, rfl⟩

private theorem execute_or (s : RAMMachine) (p : CallState)
    (known : s.regs.get? .x5 = some p.prior) :
    (execute_ITYPE 64 (r 5) (r 5) .ORI).run s =
      .ok (.Retire_Success ()) (put s .x5 (value p)) := by
  have read : (rX_bits (r 5)).run s = .ok p.prior s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 _ known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_load (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 5)).run s = .ok data s)
    (write : (vmem_write (r 10) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 5) (r 10) 8).run s = .ok (.Retire_Success ()) t := by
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
    (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE 0 (r 5) (r 10) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 10)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address pointer]
  have rd : (rX_bits (r 5)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 10) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 10#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access


private theorem frame_advance (footprint : Nat → Prop) (s : RAMMachine) (pc : Address)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ResidentFrame footprint s (advance s pc reg v) := by
  unfold advance
  exact resident_trans (resident_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (resident_trans (resident_put footprint _ reg v scratch)
      (resident_put footprint _ .PC pc (by simp [ScratchRegister])))

private theorem frame1 (c : Context) : ResidentFrame c.footprint c.p.entry (call1 c.p) :=
  frame_advance _ _ _ _ _ (by simp [ScratchRegister])

private theorem frame2 (c : Context) : ResidentFrame c.footprint c.p.entry (call2 c.p) :=
  resident_trans (frame1 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ResidentFrame c.footprint c.p.entry s) (pc : Address) :
    ResidentFrame c.footprint c.p.entry (put s .nextPC pc) :=
  resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frame3 (c : Context) : ResidentFrame c.footprint c.p.entry (call3 c.p) := by
  unfold call3
  exact resident_trans (frameStage c (frame2 c) _)
    (resident_trans (resident_patchWord _ _ _ _ c.separate)
      (resident_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame4 (c : Context) : ResidentFrame c.footprint c.p.entry (call4 c.p) :=
  resident_trans (frame3 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

/-- A store may change an entry byte in the flags word while preserving the
invocation's protected frame. -/
theorem mutable_flags_in_frame (c : Context) (word : Address) (i : Nat) (hi : i < 8)
    (changed : c.p.entry.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? ≠
      some ((word >>> (8 * i)).setWidth 8)) :
    ResidentFrame c.footprint c.p.entry (patchWord c.p.entry c.p.physical word) ∧
    (patchWord c.p.entry c.p.physical word).mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? ≠
      c.p.entry.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? := by
  refine ⟨resident_patchWord _ _ _ _ c.separate, ?_⟩
  rw [patchWord_byte c.p.entry c.p.physical word i hi]
  exact Ne.symm changed

private theorem fetch_at (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ResidentFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
      else .F_Base (highHalf c.mapping c.p.pc i ++ imageHalf i)) s := by
  exact fetch_from_mapping _ _ _ pc (c.codeAligned i hi) (zca_of_frame frame.protectedFrame c.misa)
    (initialFetchGranules_to_fetchGranules (c.fetch s frame i hi))

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ResidentFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame.protectedFrame c.misa c.supervisor c.machine c.privilege

private theorem input_word (c : Context) (s : RAMMachine)
    (frame : ResidentFrame c.footprint c.p.entry s)
    (inputUnchanged : ∀ i, i < 8 → s.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? =
      c.p.entry.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]?)
    (pointer : s.regs.get? .x10 = some c.p.flags) :
    (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok c.p.prior) s := by
  have source : (rX_bits (r 10)).run s = .ok c.p.flags s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, modeAtRead⟩ := c.mode s frame.1
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  obtain ⟨unmasked, translated, loaded⟩ := c.load s frame inputUnchanged
  have ram : OrdinaryRead c.mapping s c.p.flags 8 (.Load .Data) :=
    ⟨c.p.physical, translated, loaded⟩
  have zero : c.p.flags + (0 : Address) = c.p.flags := by
    change c.p.flags + 0#64 = c.p.flags
    exact BitVec.add_zero _
  have read := registerWordRead (mapping := c.mapping) (off := 0) (r 10) source
    (by rw [zero]; exact unmasked) status mode atStatus' mprv user
    modeAtRead (by rw [zero]; exact ram)
    (by rw [zero]; exact c.flagsAligned)
  simpa only [zero, ← c.prior] using read

private theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have pc : c.p.entry.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 0) := by simpa using c.pc
  have fetched : (fetch ()).run c.p.entry = .ok (.F_Base 0x00053283) c.p.entry := by
    have high : highHalf c.mapping c.p.pc 0 = 0x0005 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 0 (by decide) (resident_refl _ _) pc,
      show imageHalf 0 = 0x3283 by decide +kernel, high]
    rfl
  let staged := put c.p.entry .nextPC (c.p.pc + 4)
  have pointer : staged.regs.get? .x10 = some c.p.flags := by
    simp [staged, put, Std.ExtDHashMap.get?_insert, c.flagsReg]
  have read := input_word c staged (frameStage c (resident_refl _ _) _) (fun _ _ => rfl) pointer
  apply retire_base executeSite 0x00053283 (.LOAD (0, r 10, r 5, false, 8))
    c.p.pc (c.p.pc + 4) c.pc fetched (decode_load _ (landing_disabled c (resident_refl _ _)))
    (after := put staged .x5 c.p.prior)
  · exact execute_load _ _ read
  · simp [staged, put, Std.ExtDHashMap.get?_insert]

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_Base 0x0402e293) (call1 c.p) := by
    have high : highHalf c.mapping c.p.pc 4 = 0x0402 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 4 (by decide) (frame1 c) pc,
      show imageHalf 4 = 0xe293 by decide +kernel, high]
    rfl
  let staged := put (call1 c.p) .nextPC (c.p.pc + 4 + 4)
  have prior : staged.regs.get? .x5 = some c.p.prior := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have next : c.p.pc + 4 + 4 = c.p.pc + 8 := by bv_omega
  have step := retire_base executeSite 0x0402e293 (.ITYPE (64, r 5, r 5, .ORI))
    (c.p.pc + 4) (c.p.pc + 4 + 4) pc fetched (decode_or _ (landing_disabled c (frame1 c)))
    (after := put staged .x5 (value c.p))
    (execute_or _ c.p prior) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call2, advance, next] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 8) := by
    simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call2 c.p) = .ok (.F_Base 0x00553023) (call2 c.p) := by
    have high : highHalf c.mapping c.p.pc 8 = 0x0055 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 8 (by decide) (frame2 c) pc,
      show imageHalf 8 = 0x3023 by decide +kernel, high]
    rfl
  let staged := put (call2 c.p) .nextPC (c.p.pc + 8 + 4)
  have pointer : staged.regs.get? .x10 = some c.p.flags := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.flagsReg]
  have data : staged.regs.get? .x5 = some (value c.p) := by
    simp [staged, call2, advance, put, Std.ExtDHashMap.get?_insert]
  have lease := c.store staged (frameStage c (frame2 c) (c.p.pc + 8 + 4))
  have next : c.p.pc + 8 + 4 = c.p.pc + 12 := by bv_omega
  have step := retire_base executeSite 0x00553023 (.STORE (0, r 5, r 10, 8))
    (c.p.pc + 8) (c.p.pc + 8 + 4) pc fetched (decode_store _ (landing_disabled c (frame2 c)))
    (after := patchWord staged c.p.physical (value c.p))
    (store64_mapped staged _ _ _ lease c.flagsAligned pointer data)
    (by simp [patchWord, patchRAM, staged, put, Std.ExtDHashMap.get?_insert,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide])
  simpa only [staged, call3, next] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 12) := by
    simp [call3, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_RVC 0x4501) (call3 c.p) := by
    rw [fetch_at c 12 (by decide) (frame3 c) pc]
    rfl
  let staged := put (call3 c.p) .nextPC (c.p.pc + 12 + 2)
  have next : c.p.pc + 12 + 2 = c.p.pc + 14 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 12) (c.p.pc + 12 + 2) pc fetched (decode_zero _ (zca_of_frame (frame3 c).protectedFrame c.misa))
    (after := put staged .x10 0)
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, next] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 14) := by
    simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call4 c.p) = .ok (.F_RVC 0x8082) (call4 c.p) := by
    rw [fetch_at c 14 (by decide) (frame4 c) pc]
    rfl
  let staged := put (call4 c.p) .nextPC (c.p.pc + 14 + 2)
  have frame : ResidentFrame c.footprint c.p.entry staged :=
    frameStage c (frame4 c) (c.p.pc + 14 + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some (c.p.pc + 14 + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : c.p.pc + 14 + 2 = c.p.pc + 16 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 14) c.p.target pc fetched (decode_return _ (zca_of_frame (frame4 c).protectedFrame c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame.protectedFrame c.misa)
      (landing_disabled c frame))
    (by simp [put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, next] using step

theorem retirement_prefixes (c : Context) :
    (retireSteps 1).run c.p.entry = .ok true (call1 c.p) ∧
    (retireSteps 2).run c.p.entry = .ok true (call2 c.p) ∧
    (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
    (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
    (retireSteps 5).run c.p.entry = .ok true (call5 c.p) := by
  simp only [retireSteps, run_bind, step1 c, step2 c, step3 c, step4 c, step5 c, run_pure, if_true, and_self]

end Quic.StreamResetAcked.RISCV64
