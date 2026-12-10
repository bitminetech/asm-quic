import Requirements.QuicRecordAtRISCV64Equal
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM
import Proofs.QuicRecordAtReference

noncomputable section
namespace Quic.RecordAt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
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
    (encdec_backwards 0x7ff50693).run s = .ok (.ITYPE (2047, r 10, r 13, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0a16b703).run s = .ok (.LOAD (161, r 13, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x619c).run s = .ok (.C_LD (0, cr 3, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x973e).run s = .ok (.C_ADD (r 14, r 15)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0996b783).run s = .ok (.LOAD (153, r 13, r 15, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00f73833).run s = .ok (.RTYPE (r 15, r 14, r 16, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x187d).run s = .ok (.C_ADDI (-1, r 16)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode22 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0107f7b3).run s = .ok (.RTYPE (r 16, r 15, r 15, .AND)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode26 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8f1d).run s = .ok (.C_SUB (cr 6, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode28 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x071e).run s = .ok (.C_SLLI (7, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode30 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0916b783).run s = .ok (.LOAD (145, r 13, r 15, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode36 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe218).run s = .ok (.C_SD (0, cr 4, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode38 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode40 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_load14 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 13) 161 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 161 (r 13) (r 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load0 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 15) false 8).run s =
      .ok (.Retire_Success ()) (put s .x15 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load153 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 13) 153 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 153 (r 13) (r 15) false 8).run s =
      .ok (.Retire_Success ()) (put s .x15 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load145 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 13) 145 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 145 (r 13) (r 15) false 8).run s =
      .ok (.Retire_Success ()) (put s .x15 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 14)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 14) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (pointer : s.regs.get? .x12 = some address)
    (source : s.regs.get? .x14 = some data) :
    (execute_STORE 0 (r 14) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 14)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access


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

private theorem frame5 (c : Context) : ProtectedFrame c.footprint c.p.entry (call5 c.p) :=
  frame_trans (frame4 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame6 (c : Context) : ProtectedFrame c.footprint c.p.entry (call6 c.p) :=
  frame_trans (frame5 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame7 (c : Context) : ProtectedFrame c.footprint c.p.entry (call7 c.p) :=
  frame_trans (frame6 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame8 (c : Context) : ProtectedFrame c.footprint c.p.entry (call8 c.p) :=
  frame_trans (frame7 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame9 (c : Context) : ProtectedFrame c.footprint c.p.entry (call9 c.p) :=
  frame_trans (frame8 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame10 (c : Context) : ProtectedFrame c.footprint c.p.entry (call10 c.p) :=
  frame_trans (frame9 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame11 (c : Context) : ProtectedFrame c.footprint c.p.entry (call11 c.p) :=
  frame_trans (frame10 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame12 (c : Context) : ProtectedFrame c.footprint c.p.entry (call12 c.p) :=
  frame_trans (frame11 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame13 (c : Context) : ProtectedFrame c.footprint c.p.entry (call13 c.p) := by
  unfold call13
  exact frame_trans (frameStage c (frame12 c) _)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame14 (c : Context) : ProtectedFrame c.footprint c.p.entry (call14 c.p) :=
  frame_trans (frame13 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem fetch_at (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
      else .F_Base (highHalf c.mapping c.p.pc i ++ imageHalf i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem input_word (c : Context) {s : RAMMachine} (offset immediate : Address)
    (off : offset = 0x8a0 ∨ offset = 0x898 ∨ offset = 0x890) (sum : 2047 + immediate = offset)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x13 = some (c.p.input + 2047)) :
    (vmem_read (r 13) immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (c.p.input + offset) 8)) s := by
  have source : (rX_bits (r 13)).run s = .ok (c.p.input + 2047) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ pointer]
  have address : c.p.input + 2047 + immediate = c.p.input + offset := by
    rw [BitVec.add_assoc, sum]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have aligned : (c.p.input + offset).toNat % 8 = 0 := by
    rcases off with rfl | rfl | rfl <;>
      simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide,
        Nat.add_mod, c.inputAligned]
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2
    (c.loadScope offset off) (c.load offset off)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked offset off)
  rw [← address] at unm ram aligned
  have read := registerWordRead (r 13) source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem index_word (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x11 = some c.p.indexPtr) :
    (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping c.p.indexPtr 8)) s := by
  have source : (rX_bits (r 11)).run s = .ok c.p.indexPtr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.indexScope c.indexLoad
  have unm := c.platform.transformLoad _ _ _ frame.1 c.indexUnmasked
  have read := registerWordRead (r 11) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using ram)
    (by simpa using c.indexAligned)
  simpa using read

private theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have pc : c.p.entry.regs.get? .PC = some (c.p.pc) := by
    exact c.pc
  have fetched : (fetch ()).run c.p.entry = .ok (.F_Base 0x7ff50693) c.p.entry := by
    have high : highHalf c.mapping c.p.pc 0 = 0x7ff5 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 0 (by decide) (frame_refl _ _) (by simpa using pc),
      show imageHalf 0 = 0x0693 by decide +kernel, high]
    rfl
  let staged := put c.p.entry .nextPC ((c.p.pc) + 4)
  have reg10 : staged.regs.get? .x10 = some (c.p.input) := by
    simp [staged, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read10 : (rX_bits (r 10)).run staged = .ok (c.p.input) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 _ reg10]
  have exec : (executeSite (.ITYPE (2047, r 10, r 13, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (c.p.input + 2047)) := by
    simp only [executeSite, execute_ITYPE, run_bind, run_pure, read10]
    rfl
  have next : (c.p.pc) + 4 = c.p.pc + 4 := by bv_omega
  have step := retire_base executeSite 0x7ff50693 (.ITYPE (2047, r 10, r 13, .ADDI))
    (c.p.pc) ((c.p.pc) + 4) pc fetched (decode0 _ (landing_disabled c (frame_refl _ _)))
    (after := put staged .x13 (c.p.input + 2047))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call1, advance, next] using step

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_Base 0x0a16b703) (call1 c.p) := by
    have high : highHalf c.mapping c.p.pc 4 = 0x0a16 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 4 (by decide) (frame1 c) pc,
      show imageHalf 4 = 0xb703 by decide +kernel, high]
    rfl
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 4) + 4)
  have reg13 : staged.regs.get? .x13 = some (c.p.input + 2047) := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read := input_word c 0x8a0 161 (Or.inl rfl) (by decide)
    (frameStage c (frame1 c) ((c.p.pc + 4) + 4)) reg13
  rw [← c.head] at read
  have next : (c.p.pc + 4) + 4 = c.p.pc + 8 := by bv_omega
  have step := retire_base executeSite 0x0a16b703 (.LOAD (161, r 13, r 14, false, 8))
    (c.p.pc + 4) ((c.p.pc + 4) + 4) pc fetched (decode4 _ (landing_disabled c (frame1 c)))
    (after := put staged .x14 (c.p.head))
    (execute_load14 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call2, advance, next] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 8) := by
    simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call2 c.p) = .ok (.F_RVC 0x619c) (call2 c.p) := by
    rw [fetch_at c 8 (by decide) (frame2 c) pc]
    rfl
  let staged := put (call2 c.p) .nextPC ((c.p.pc + 8) + 2)
  have reg11 : staged.regs.get? .x11 = some (c.p.indexPtr) := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read := index_word c (frameStage c (frame2 c) ((c.p.pc + 8) + 2)) reg11
  rw [← c.index] at read
  have next : (c.p.pc + 8) + 2 = c.p.pc + 10 := by bv_omega
  have step := retire_compressed executeSite 0x619c (.C_LD (0, cr 3, cr 7))
    (c.p.pc + 8) ((c.p.pc + 8) + 2) pc fetched (decode8 _ (zca_of_frame (frame2 c) c.misa))
    (after := put staged .x15 (c.p.index))
    (execute_load0 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call3, advance, next] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 10) := by
    simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_RVC 0x973e) (call3 c.p) := by
    rw [fetch_at c 10 (by decide) (frame3 c) pc]
    rfl
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 10) + 2)
  have reg14 : staged.regs.get? .x14 = some (c.p.head) := by
    simp [staged, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read14 : (rX_bits (r 14)).run staged = .ok (c.p.head) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have reg15 : staged.regs.get? .x15 = some (c.p.index) := by
    simp [staged, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read15 : (rX_bits (r 15)).run staged = .ok (c.p.index) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have exec : (executeSite (.C_ADD (r 14, r 15))).run staged =
      .ok (.Retire_Success ()) (put staged .x14 (sum c.p)) := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read14, read15]
    rfl
  have next : (c.p.pc + 10) + 2 = c.p.pc + 12 := by bv_omega
  have step := retire_compressed executeSite 0x973e (.C_ADD (r 14, r 15))
    (c.p.pc + 10) ((c.p.pc + 10) + 2) pc fetched (decode10 _ (zca_of_frame (frame3 c) c.misa))
    (after := put staged .x14 (sum c.p))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, next] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 12) := by
    simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call4 c.p) = .ok (.F_Base 0x0996b783) (call4 c.p) := by
    have high : highHalf c.mapping c.p.pc 12 = 0x0996 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 12 (by decide) (frame4 c) pc,
      show imageHalf 12 = 0xb783 by decide +kernel, high]
    rfl
  let staged := put (call4 c.p) .nextPC ((c.p.pc + 12) + 4)
  have reg13 : staged.regs.get? .x13 = some (c.p.input + 2047) := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read := input_word c 0x898 153 (Or.inr (Or.inl rfl)) (by decide)
    (frameStage c (frame4 c) ((c.p.pc + 12) + 4)) reg13
  rw [← c.capacity] at read
  have next : (c.p.pc + 12) + 4 = c.p.pc + 16 := by bv_omega
  have step := retire_base executeSite 0x0996b783 (.LOAD (153, r 13, r 15, false, 8))
    (c.p.pc + 12) ((c.p.pc + 12) + 4) pc fetched (decode12 _ (landing_disabled c (frame4 c)))
    (after := put staged .x15 (c.p.capacity))
    (execute_load153 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, next] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 16) := by
    simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call5 c.p) = .ok (.F_Base 0x00f73833) (call5 c.p) := by
    have high : highHalf c.mapping c.p.pc 16 = 0x00f7 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 16 (by decide) (frame5 c) pc,
      show imageHalf 16 = 0x3833 by decide +kernel, high]
    rfl
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 16) + 4)
  have reg14 : staged.regs.get? .x14 = some (sum c.p) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read14 : (rX_bits (r 14)).run staged = .ok (sum c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have reg15 : staged.regs.get? .x15 = some (c.p.capacity) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read15 : (rX_bits (r 15)).run staged = .ok (c.p.capacity) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have exec : (executeSite (.RTYPE (r 15, r 14, r 16, .SLTU))).run staged =
      .ok (.Retire_Success ()) (put staged .x16 (below c.p)) := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read14, read15]
    by_cases h : (sum c.p).toNat < c.p.capacity.toNat <;>
      simp [zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, below, h] <;> rfl
  have next : (c.p.pc + 16) + 4 = c.p.pc + 20 := by bv_omega
  have step := retire_base executeSite 0x00f73833 (.RTYPE (r 15, r 14, r 16, .SLTU))
    (c.p.pc + 16) ((c.p.pc + 16) + 4) pc fetched (decode16 _ (landing_disabled c (frame5 c)))
    (after := put staged .x16 (below c.p))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, next] using step

private theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 20) := by
    simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call6 c.p) = .ok (.F_RVC 0x187d) (call6 c.p) := by
    rw [fetch_at c 20 (by decide) (frame6 c) pc]
    rfl
  let staged := put (call6 c.p) .nextPC ((c.p.pc + 20) + 2)
  have reg16 : staged.regs.get? .x16 = some (below c.p) := by
    simp [staged, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read16 : (rX_bits (r 16)).run staged = .ok (below c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x16 _ reg16]
  have exec : (executeSite (.C_ADDI (-1, r 16))).run staged =
      .ok (.Retire_Success ()) (put staged .x16 (below c.p - 1)) := by
    change (execute_ITYPE 4095 (r 16) (r 16) .ADDI).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read16, BitVec.sub_eq_add_neg]
    rfl
  have next : (c.p.pc + 20) + 2 = c.p.pc + 22 := by bv_omega
  have step := retire_compressed executeSite 0x187d (.C_ADDI (-1, r 16))
    (c.p.pc + 20) ((c.p.pc + 20) + 2) pc fetched (decode20 _ (zca_of_frame (frame6 c) c.misa))
    (after := put staged .x16 (below c.p - 1))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, advance, next] using step

private theorem step8 (c : Context) :
    (retireFetched executeSite).run (call7 c.p) = .ok true (call8 c.p) := by
  have pc : (call7 c.p).regs.get? .PC = some (c.p.pc + 22) := by
    simp [call7, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call7 c.p) = .ok (.F_Base 0x0107f7b3) (call7 c.p) := by
    have high : highHalf c.mapping c.p.pc 22 = 0x0107 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 22 (by decide) (frame7 c) pc,
      show imageHalf 22 = 0xf7b3 by decide +kernel, high]
    rfl
  let staged := put (call7 c.p) .nextPC ((c.p.pc + 22) + 4)
  have reg15 : staged.regs.get? .x15 = some (c.p.capacity) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read15 : (rX_bits (r 15)).run staged = .ok (c.p.capacity) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have reg16 : staged.regs.get? .x16 = some (below c.p - 1) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read16 : (rX_bits (r 16)).run staged = .ok (below c.p - 1) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x16 _ reg16]
  have exec : (executeSite (.RTYPE (r 16, r 15, r 15, .AND))).run staged =
      .ok (.Retire_Success ()) (put staged .x15 (c.p.capacity &&& (below c.p - 1))) := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read15, read16]
    rfl
  have next : (c.p.pc + 22) + 4 = c.p.pc + 26 := by bv_omega
  have step := retire_base executeSite 0x0107f7b3 (.RTYPE (r 16, r 15, r 15, .AND))
    (c.p.pc + 22) ((c.p.pc + 22) + 4) pc fetched (decode22 _ (landing_disabled c (frame7 c)))
    (after := put staged .x15 (c.p.capacity &&& (below c.p - 1)))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call8, advance, next] using step

private theorem step9 (c : Context) :
    (retireFetched executeSite).run (call8 c.p) = .ok true (call9 c.p) := by
  have pc : (call8 c.p).regs.get? .PC = some (c.p.pc + 26) := by
    simp [call8, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call8 c.p) = .ok (.F_RVC 0x8f1d) (call8 c.p) := by
    rw [fetch_at c 26 (by decide) (frame8 c) pc]
    rfl
  let staged := put (call8 c.p) .nextPC ((c.p.pc + 26) + 2)
  have reg14 : staged.regs.get? .x14 = some (sum c.p) := by
    simp [staged, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read14 : (rX_bits (r 14)).run staged = .ok (sum c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have reg15 : staged.regs.get? .x15 = some (c.p.capacity &&& (below c.p - 1)) := by
    simp [staged, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read15 : (rX_bits (r 15)).run staged = .ok (c.p.capacity &&& (below c.p - 1)) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have exec : (executeSite (.C_SUB (cr 6, cr 7))).run staged =
      .ok (.Retire_Success ()) (put staged .x14 (slot c.p)) := by
    change (execute_RTYPE (r 15) (r 14) (r 14) .SUB).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read14, read15]
    rfl
  have next : (c.p.pc + 26) + 2 = c.p.pc + 28 := by bv_omega
  have step := retire_compressed executeSite 0x8f1d (.C_SUB (cr 6, cr 7))
    (c.p.pc + 26) ((c.p.pc + 26) + 2) pc fetched (decode26 _ (zca_of_frame (frame8 c) c.misa))
    (after := put staged .x14 (slot c.p))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call9, advance, next] using step

private theorem step10 (c : Context) :
    (retireFetched executeSite).run (call9 c.p) = .ok true (call10 c.p) := by
  have pc : (call9 c.p).regs.get? .PC = some (c.p.pc + 28) := by
    simp [call9, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call9 c.p) = .ok (.F_RVC 0x071e) (call9 c.p) := by
    rw [fetch_at c 28 (by decide) (frame9 c) pc]
    rfl
  let staged := put (call9 c.p) .nextPC ((c.p.pc + 28) + 2)
  have reg14 : staged.regs.get? .x14 = some (slot c.p) := by
    simp [staged, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read14 : (rX_bits (r 14)).run staged = .ok (slot c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have exec : (executeSite (.C_SLLI (7, r 14))).run staged =
      .ok (.Retire_Success ()) (put staged .x14 (slot c.p <<< (7 : Nat))) := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read14]
    rfl
  have next : (c.p.pc + 28) + 2 = c.p.pc + 30 := by bv_omega
  have step := retire_compressed executeSite 0x071e (.C_SLLI (7, r 14))
    (c.p.pc + 28) ((c.p.pc + 28) + 2) pc fetched (decode28 _ (zca_of_frame (frame9 c) c.misa))
    (after := put staged .x14 (slot c.p <<< (7 : Nat)))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call10, advance, next] using step

private theorem step11 (c : Context) :
    (retireFetched executeSite).run (call10 c.p) = .ok true (call11 c.p) := by
  have pc : (call10 c.p).regs.get? .PC = some (c.p.pc + 30) := by
    simp [call10, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call10 c.p) = .ok (.F_Base 0x0916b783) (call10 c.p) := by
    have high : highHalf c.mapping c.p.pc 30 = 0x0916 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 30 (by decide) (frame10 c) pc,
      show imageHalf 30 = 0xb783 by decide +kernel, high]
    rfl
  let staged := put (call10 c.p) .nextPC ((c.p.pc + 30) + 4)
  have reg13 : staged.regs.get? .x13 = some (c.p.input + 2047) := by
    simp [staged, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read := input_word c 0x890 145 (Or.inr (Or.inr rfl)) (by decide)
    (frameStage c (frame10 c) ((c.p.pc + 30) + 4)) reg13
  rw [← c.ringBase] at read
  have next : (c.p.pc + 30) + 4 = c.p.pc + 34 := by bv_omega
  have step := retire_base executeSite 0x0916b783 (.LOAD (145, r 13, r 15, false, 8))
    (c.p.pc + 30) ((c.p.pc + 30) + 4) pc fetched (decode30 _ (landing_disabled c (frame10 c)))
    (after := put staged .x15 (c.p.ringBase))
    (execute_load145 _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call11, advance, next] using step

private theorem step12 (c : Context) :
    (retireFetched executeSite).run (call11 c.p) = .ok true (call12 c.p) := by
  have pc : (call11 c.p).regs.get? .PC = some (c.p.pc + 34) := by
    simp [call11, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call11 c.p) = .ok (.F_RVC 0x973e) (call11 c.p) := by
    rw [fetch_at c 34 (by decide) (frame11 c) pc]
    rfl
  let staged := put (call11 c.p) .nextPC ((c.p.pc + 34) + 2)
  have reg14 : staged.regs.get? .x14 = some (slot c.p <<< (7 : Nat)) := by
    simp [staged, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read14 : (rX_bits (r 14)).run staged = .ok (slot c.p <<< (7 : Nat)) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have reg15 : staged.regs.get? .x15 = some (c.p.ringBase) := by
    simp [staged, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have read15 : (rX_bits (r 15)).run staged = .ok (c.p.ringBase) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have exec : (executeSite (.C_ADD (r 14, r 15))).run staged =
      .ok (.Retire_Success ()) (put staged .x14 (value c.p)) := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read14, read15]
    simp [value, BitVec.add_comm]
    rfl
  have next : (c.p.pc + 34) + 2 = c.p.pc + 36 := by bv_omega
  have step := retire_compressed executeSite 0x973e (.C_ADD (r 14, r 15))
    (c.p.pc + 34) ((c.p.pc + 34) + 2) pc fetched (decode10 _ (zca_of_frame (frame11 c) c.misa))
    (after := put staged .x14 (value c.p))
    (exec) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call12, advance, next] using step

private theorem step13 (c : Context) :
    (retireFetched executeSite).run (call12 c.p) = .ok true (call13 c.p) := by
  have pc : (call12 c.p).regs.get? .PC = some (c.p.pc + 36) := by
    simp [call12, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call12 c.p) = .ok (.F_RVC 0xe218) (call12 c.p) := by
    rw [fetch_at c 36 (by decide) (frame12 c) pc]
    rfl
  let staged := put (call12 c.p) .nextPC ((c.p.pc + 36) + 2)
  have reg12 : staged.regs.get? .x12 = some (c.p.output) := by
    simp [staged, call12, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have reg14 : staged.regs.get? .x14 = some (value c.p) := by
    simp [staged, call12, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg, c.indexReg, c.outputReg]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame12 c) ((c.p.pc + 36) + 2)) c.output
  have next : (c.p.pc + 36) + 2 = c.p.pc + 38 := by bv_omega
  have step := retire_compressed executeSite 0xe218 (.C_SD (0, cr 4, cr 6))
    (c.p.pc + 36) ((c.p.pc + 36) + 2) pc fetched (decode36 _ (zca_of_frame (frame12 c) c.misa))
    (after := patchWord staged c.p.physical (value c.p))
    (store64_mapped staged _ _ _ lease c.outputAligned reg12 reg14) (by simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call13, advance, next] using step

private theorem step14 (c : Context) :
    (retireFetched executeSite).run (call13 c.p) = .ok true (call14 c.p) := by
  have pc : (call13 c.p).regs.get? .PC = some (c.p.pc + 38) := by
    simp [call13, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call13 c.p) = .ok (.F_RVC 0x4501) (call13 c.p) := by
    rw [fetch_at c 38 (by decide) (frame13 c) pc]
    rfl
  let staged := put (call13 c.p) .nextPC ((c.p.pc + 38) + 2)
  have next : (c.p.pc + 38) + 2 = c.p.pc + 40 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 38) ((c.p.pc + 38) + 2) pc fetched (decode38 _ (zca_of_frame (frame13 c) c.misa))
    (after := put staged .x10 (0))
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call14, advance, next] using step

private theorem step15 (c : Context) :
    (retireFetched executeSite).run (call14 c.p) = .ok true (call15 c.p) := by
  have pc : (call14 c.p).regs.get? .PC = some (c.p.pc + 40) := by
    simp [call14, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call14 c.p) = .ok (.F_RVC 0x8082) (call14 c.p) := by
    rw [fetch_at c 40 (by decide) (frame14 c) pc]
    rfl
  let staged := put (call14 c.p) .nextPC ((c.p.pc + 40) + 2)
  have frame : ProtectedFrame c.footprint c.p.entry staged :=
    frameStage c (frame14 c) ((c.p.pc + 40) + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 40) + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : (c.p.pc + 40) + 2 = c.p.pc + 42 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 40) (c.p.target) pc fetched (decode40 _ (zca_of_frame (frame14 c) c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame c.misa) (landing_disabled c frame)) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call15, advance, next] using step

theorem retirement_prefixes (c : Context) :
    (retireSteps 1).run c.p.entry = .ok true (call1 c.p) ∧
    (retireSteps 2).run c.p.entry = .ok true (call2 c.p) ∧
    (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
    (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
    (retireSteps 5).run c.p.entry = .ok true (call5 c.p) ∧
    (retireSteps 6).run c.p.entry = .ok true (call6 c.p) ∧
    (retireSteps 7).run c.p.entry = .ok true (call7 c.p) ∧
    (retireSteps 8).run c.p.entry = .ok true (call8 c.p) ∧
    (retireSteps 9).run c.p.entry = .ok true (call9 c.p) ∧
    (retireSteps 10).run c.p.entry = .ok true (call10 c.p) ∧
    (retireSteps 11).run c.p.entry = .ok true (call11 c.p) ∧
    (retireSteps 12).run c.p.entry = .ok true (call12 c.p) ∧
    (retireSteps 13).run c.p.entry = .ok true (call13 c.p) ∧
    (retireSteps 14).run c.p.entry = .ok true (call14 c.p) ∧
    (retireSteps 15).run c.p.entry = .ok true (call15 c.p) := by
  simp only [retireSteps, run_bind, step1 c, step2 c, step3 c, step4 c, step5 c, step6 c, step7 c, step8 c, step9 c, step10 c, step11 c, step12 c, step13 c, step14 c, step15 c, run_pure, if_true, and_self]

end Quic.RecordAt.RISCV64
