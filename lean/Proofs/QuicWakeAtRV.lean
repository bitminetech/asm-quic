import Expected.QuicWakeAtRV
import Proofs.QuicWakeAtContract
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.WakeAt.RISCV64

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
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6110).run s = .ok (.C_LD (0, cr 2, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6194).run s = .ok (.C_LD (0, cr 3, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00d67363).run s = .ok (.BTYPE (6, r 13, r 12, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe190).run s = .ok (.C_SD (0, cr 3, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_load0 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load2 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 12)).run s = .ok data s)
    (write : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 12) (r 11) 8).run s = .ok (.Retire_Success ()) t := by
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
    (source : s.regs.get? .x12 = some data) :
    (execute_STORE 0 (r 12) (r 11) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 11)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have rd : (rX_bits (r 12)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 data source]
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

private theorem branchGE (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BGEU).run s = .ok (.Retire_Success ())
      (if lhs.toNat < rhs.toNat then s else put s .nextPC target) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zKzJ_u lhs rhs = decide (¬ lhs.toNat < rhs.toNat) := by
    simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = _
    apply Bool.eq_iff_iff.mpr
    simp <;> omega
  by_cases lt : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE, run_bind, left, right, cmd, lt, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]


private def call1 (p : CallState) := advance p.entry (p.pc + 2) .x12 p.time
private def call2 (p : CallState) := advance (call1 p) (p.pc + 4) .x13 p.wake
private def branch (p : CallState) := put (call2 p) .nextPC (p.pc + 8)
private def call3 (p : CallState) := put (branch p) .PC (p.pc + 8)
private def skip (p : CallState) := put (put (branch p) .nextPC (p.pc + 10)) .PC (p.pc + 10)
private def call4 (p : CallState) := put (patchWord
  (put (call3 p) .nextPC (p.pc + 10)) p.physical p.time) .PC (p.pc + 10)
private def tailState (p : CallState) := if p.time < p.wake then call4 p else skip p
private def call5 (p : CallState) := advance (tailState p) (p.pc + 12) .x10 0
private def call6 (p : CallState) := put (put (put (call5 p) .nextPC (p.pc + 14))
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
  frame_trans (frameStage c (frame2 c) _) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frameTail (c : Context) : ProtectedFrame c.footprint c.p.entry (tailState c.p) := by
  unfold tailState
  split
  · exact frame_trans (frameStage c (frame3 c) _)
      (frame_trans (frame_patchWord _ _ _ _ c.separate) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  · exact frame_trans (frameStage c (frameStage c (frame2 c) _) _)
      (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frame5 (c : Context) : ProtectedFrame c.footprint c.p.entry (call5 c.p) :=
  frame_trans (frameTail c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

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

private theorem input_word (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x10 = some c.p.input) :
    (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping c.p.input 8)) s := by
  have source : (rX_bits (r 10)).run s = .ok c.p.input s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.loadScope c.load
  have unm := c.platform.transformLoad _ _ _ frame.1 c.unmasked
  have read := registerWordRead (r 10) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using ram)
    (by simpa using c.inputAligned)
  simpa using read

private theorem wake_word (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame (fun _ => True) c.p.entry s)
    (pointer : s.regs.get? .x11 = some c.p.output) :
    (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping c.p.output 8)) s := by
  have source : (rX_bits (r 11)).run s = .ok c.p.output s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.wakePlatform.transport _ _ _ _ _ frame.1 frame.2 ⟨rfl,rfl,rfl⟩ c.wakeLoad
  have unm := c.wakePlatform.transformLoad _ _ _ frame.1 c.wakeUnmasked
  have read := registerWordRead (r 11) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.wakePlatform.userMode _ _ _ frame.1 entryMode) (by simpa using ram)
    (by simpa using c.outputAligned)
  simpa using read

private theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have fetched : (fetch ()).run c.p.entry = .ok (.F_RVC 0x6110) c.p.entry := by
    rw [fetch_at c 0 (by decide) (frame_refl _ _) (by simpa using c.pc)]
    rfl
  let staged := put c.p.entry .nextPC (c.p.pc + 2)
  have reg10 : staged.regs.get? .x10 = some c.p.input := by
    simp [staged, put, Std.ExtDHashMap.get?_insert, c.inputReg]
  have read := input_word c (frameStage c (frame_refl _ _) _) reg10
  rw [← c.time] at read
  have step := retire_compressed executeSite 0x6110 (.C_LD (0, cr 2, cr 4))
    c.p.pc (c.p.pc + 2) c.pc fetched (decode0 _ (zca_of_frame (frame_refl c.footprint _) c.misa))
    (after := put staged .x12 c.p.time)
    (execute_load0 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  exact step


private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 2) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_RVC 0x6194) (call1 c.p) := by
    rw [fetch_at c 2 (by decide) (frame1 c) pc]
    rfl
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 2) + 2)
  have reg11 : staged.regs.get? .x11 = some c.p.output := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have frame : ProtectedFrame (fun _ => True) c.p.entry staged :=
    frame_trans (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have read := wake_word c frame reg11
  rw [← c.wake] at read
  have step := retire_compressed executeSite 0x6194 (.C_LD (0, cr 3, cr 5))
    (c.p.pc + 2) ((c.p.pc + 2) + 2) pc fetched (decode2 _ (zca_of_frame (frame1 c) c.misa))
    (after := put staged .x13 c.p.wake)
    (execute_load2 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged,call2,advance,show c.p.pc + 2 + 2 = c.p.pc + 4 by bv_omega] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) =
      .ok true (if c.p.time < c.p.wake then call3 c.p else skip c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call2,advance,put,Std.ExtDHashMap.get?_insert]
  have fetch4 : (fetch ()).run (call2 c.p) = .ok (.F_Base 0x00d67363) (call2 c.p) := by
    rw [fetch_at c 4 (by decide) (frame2 c) pc]
    rfl
  let s := branch c.p
  have atPC : s.regs.get? .PC = some (c.p.pc + 4) := by
    simp [s,branch,put,Std.ExtDHashMap.get?_insert,pc]
  have left : (rX_bits (r 12)).run s = .ok c.p.time s := by
    have reg : s.regs.get? .x12 = some c.p.time := by
      simp [s,branch,call2,call1,advance,put,Std.ExtDHashMap.get?_insert]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read s .x12 _ reg]
  have right : (rX_bits (r 13)).run s = .ok c.p.wake s := by
    have reg : s.regs.get? .x13 = some c.p.wake := by
      simp [s,branch,call2,advance,put,Std.ExtDHashMap.get?_insert]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read s .x13 _ reg]
  have dest : c.p.pc + 4 + sign_extend (m := 64) (6#13) = c.p.pc + 10 := by
    rw [show sign_extend (m := 64) (6#13) = 6 by decide +kernel]
    bv_omega
  have exec := branchGE s _ _ _ _ _ _ _ atPC left right dest
    (c.codeAligned 10 (by decide)) (zca_of_frame (frameStage c (frame2 c) _) c.misa)
  have decode := decode4 _ (landing_disabled c (frame2 c))
  have next : c.p.pc + 4 + 4#64 = c.p.pc + 8 := by bv_omega
  by_cases lt : c.p.time < c.p.wake
  · rw [if_pos lt]
    rw [if_pos (show c.p.time.toNat < c.p.wake.toNat from lt)] at exec
    exact retire_base executeSite _ _ _ _ pc fetch4 decode (after := s)
      (by rw [next]; exact exec) (by simp [s,branch,put,Std.ExtDHashMap.get?_insert])
  · rw [if_neg lt]
    rw [if_neg (show ¬ c.p.time.toNat < c.p.wake.toNat from lt)] at exec
    exact retire_base executeSite _ _ _ _ pc fetch4 decode (after := put s .nextPC (c.p.pc + 10))
      (by rw [next]; exact exec) (by simp [put,Std.ExtDHashMap.get?_insert])

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 8) := by
    simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_RVC 0xe190) (call3 c.p) := by
    rw [fetch_at c 8 (by decide) (frame3 c) pc]
    rfl
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 8) + 2)
  have reg11 : staged.regs.get? .x11 = some (c.p.output) := by
    simp [staged, call3, branch, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have reg12 : staged.regs.get? .x12 = some c.p.time := by
    simp [staged, call3, branch, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame3 c) ((c.p.pc + 8) + 2)) c.output
  have next : (c.p.pc + 8) + 2 = c.p.pc + 10 := by bv_omega
  have step := retire_compressed executeSite 0xe190 (.C_SD (0, cr 3, cr 4))
    (c.p.pc + 8) ((c.p.pc + 8) + 2) pc fetched (decode8 _ (zca_of_frame (frame3 c) c.misa))
    (after := patchWord staged c.p.physical c.p.time)
    (store64_mapped staged _ _ _ lease c.outputAligned reg11 reg12) (by simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, next] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (tailState c.p) = .ok true (call5 c.p) := by
  have pc : (tailState c.p).regs.get? .PC = some (c.p.pc + 10) := by
    unfold tailState; split <;> simp [call4,skip,put,Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (tailState c.p) = .ok (.F_RVC 0x4501) (tailState c.p) := by
    rw [fetch_at c 10 (by decide) (frameTail c) pc]
    rfl
  let staged := put (tailState c.p) .nextPC ((c.p.pc + 10) + 2)
  have next : (c.p.pc + 10) + 2 = c.p.pc + 12 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 10) ((c.p.pc + 10) + 2) pc fetched (decode10 _ (zca_of_frame (frameTail c) c.misa))
    (after := put staged .x10 (0))
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, next] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 12) := by
    simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call5 c.p) = .ok (.F_RVC 0x8082) (call5 c.p) := by
    rw [fetch_at c 12 (by decide) (frame5 c) pc]
    rfl
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 12) + 2)
  have frame : ProtectedFrame c.footprint c.p.entry staged :=
    frameStage c (frame5 c) ((c.p.pc + 12) + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 12) + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : (c.p.pc + 12) + 2 = c.p.pc + 14 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 12) (c.p.target) pc fetched (decode12 _ (zca_of_frame (frame5 c) c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame c.misa) (landing_disabled c frame)) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, next] using step

private theorem read_back (s t : State) (word : Address)
    (bytes : ∀ i, i < 8 → t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]? =
      some ((word >>> (8 * i)).setWidth 8)) : resultWord s t = word := by
  let f := fun a : Address => t.machine.mem[(s.context.p.physical + a).toNat]?.getD 0
  have h (i : Nat) (hi : i < 8) : f (BitVec.ofNat 64 i) = word.extractLsb' (8 * i) 8 := by
    simp only [f, bytes i hi,Option.getD_some,BitVec.setWidth_ushiftRight_eq_extractLsb]
  let packed : BitVec 64 :=
    f (BitVec.ofNat 64 7) ++ f (BitVec.ofNat 64 6) ++ f (BitVec.ofNat 64 5) ++
    f (BitVec.ofNat 64 4) ++ f (BitVec.ofNat 64 3) ++ f (BitVec.ofNat 64 2) ++
    f (BitVec.ofNat 64 1) ++ f (BitVec.ofNat 64 0)
  change packed = word
  unfold packed
  rw [h 7 (by decide),h 6 (by decide),h 5 (by decide),h 4 (by decide),h 3 (by decide),
      h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8),BitVec.extractLsb'_eq_self]

private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let t := State.mk c (call6 c.p)
  have initial : s.machine = c.p.entry := e.initial
  have atEntry : c.p.pc = load.actualEntry := e.atEntry
  have zero : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  have one : (retireSteps 1).run c.p.entry = .ok true (call1 c.p) := by
    simp only [retireSteps,run_bind,step1 c,run_pure,if_true]
  have two : (retireSteps 2).run c.p.entry = .ok true (call2 c.p) := by
    simp only [retireSteps,run_bind,step1 c,step2 c,run_pure,if_true]
  refine ⟨t,?_,?_,?_,?_⟩
  · have three := step3 c
    have five := step5 c
    have six := step6 c
    unfold call6 call5 tailState at six
    unfold call5 tailState at five
    by_cases lt : c.p.time < c.p.wake
    · have upd : updates s = true := decide_eq_true lt
      rw [if_pos lt] at three five six
      have paths : (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
          (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
          (retireSteps 5).run c.p.entry = .ok true (call5 c.p) ∧
          (retireSteps 6).run c.p.entry = .ok true (call6 c.p) := by
        unfold call6 call5 tailState
        simp only [if_pos lt,retireSteps,run_bind,step1 c,step2 c,three,step4 c,five,six,
          run_pure,if_true,and_self]
      obtain ⟨h3,h4,h5,h6⟩ := paths
      refine ⟨rfl,?_,?_,?_⟩
      · rw [upd,initial]
        exact h6
      · symm
        unfold events
        rw [upd,initial]
        simp only [if_true, show List.range 6 = [0,1,2,3,4,5] by decide,List.map_cons,List.map_nil,
          observedReg,zero,one,two,h3,h4,h5]
        simp [registered, Registered.trace, earlier, show s.context = c from rfl,lt,atEntry,
          c.pc,c.inputReg,c.outputReg,call5,tailState,call4,call3,branch,call2,call1,
          advance,put,Std.ExtDHashMap.get?_insert]
      · rw [upd]
        simp only [earlier,show s.context = c from rfl,decide_eq_true lt,fetchSites]
        rfl
    · have upd : updates s = false := decide_eq_false lt
      rw [if_neg lt] at three five six
      have paths : (retireSteps 3).run c.p.entry = .ok true (skip c.p) ∧
          (retireSteps 4).run c.p.entry = .ok true (call5 c.p) ∧
          (retireSteps 5).run c.p.entry = .ok true (call6 c.p) := by
        unfold call6 call5 tailState
        simp only [if_neg lt,retireSteps,run_bind,step1 c,step2 c,three,five,six,
          run_pure,if_true,and_self]
      obtain ⟨h3,h4,h5⟩ := paths
      refine ⟨rfl,?_,?_,?_⟩
      · rw [upd,initial]
        exact h5
      · symm
        unfold events
        rw [upd,initial]
        simp only [Bool.false_eq_true,if_false,show List.range 5 = [0,1,2,3,4] by decide,List.map_cons,List.map_nil,
          observedReg,zero,one,two,h3,h4]
        simp [registered, Registered.trace, earlier, show s.context = c from rfl,lt,atEntry,
          c.pc,c.inputReg,c.outputReg,call5,tailState,skip,branch,call2,call1,
          advance,put,Std.ExtDHashMap.get?_insert]
      · rw [upd]
        simp only [earlier,show s.context = c from rfl,decide_eq_false lt,fetchSites]
        rfl
  · change t.machine.mem = (if c.p.time < c.p.wake then
      (patchWord s.machine c.p.physical (deadline c.p.time c.p.wake)).mem else s.machine.mem) ∧
        registered.frame s t ∧ resultWord s t = deadline c.p.time c.p.wake
    rw [deadline_cases]
    by_cases lt : c.p.time < c.p.wake
    · rw [if_pos lt,if_pos lt,initial]
      have mem : t.machine.mem = (patchWord c.p.entry c.p.physical c.p.time).mem := by
        unfold t call6 call5 tailState
        rw [if_pos lt]
        rfl
      refine ⟨mem,?_,read_back s t _ ?_⟩
      · intro a outside
        change t.machine.mem[a]? = s.machine.mem[a]?
        rw [mem,initial]
        exact patchWord_outside _ _ _ _ outside
      · rw [mem]
        exact patchWord_byte _ _ _
    · rw [if_neg lt,if_neg lt,initial]
      have mem : t.machine.mem = c.p.entry.mem := by
        unfold t call6 call5 tailState
        rw [if_neg lt]
        rfl
      refine ⟨mem,?_,read_back s t _ ?_⟩
      · intro a _
        change t.machine.mem[a]? = s.machine.mem[a]?
        rw [mem,initial]
      · rw [mem]
        exact c.wakeBytes
  · constructor
    · simp [registered,t,call6,put,Std.ExtDHashMap.get?_insert, show c.p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at10 at12 at13
      change (call6 c.p).regs.get? reg = s.machine.regs.get? reg
      rw [initial]
      by_cases lt : c.p.time < c.p.wake <;>
        simp [call6,call5,tailState,lt,skip,call4,call3,branch,call2,call1,advance,patchWord,
          patchRAM,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,put,Std.ExtDHashMap.get?_insert,
          Ne.symm atPC,Ne.symm atNext,Ne.symm at10,Ne.symm at12,Ne.symm at13] <;> rfl
  · simp [registered,t,call6,call5,advance,put,Std.ExtDHashMap.get?_insert]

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

end Quic.WakeAt.RISCV64
