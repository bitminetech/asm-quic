import Requirements.QuicRoomRISCV64Equal
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM
import Proofs.QuicRoomReference
import Proofs.QuicRoomContract

noncomputable section
namespace Quic.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 1000000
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
    (encdec_backwards 0x00053683).run s = .ok (.LOAD (0, r 10, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode1 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xfe868693).run s = .ok (.ITYPE (4072, r 13, r 13, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01053703).run s = .ok (.LOAD (16, r 10, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode3 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40e686b3).run s = .ok (.RTYPE (r 14, r 13, r 13, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0005b703).run s = .ok (.LOAD (0, r 11, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode5 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e6b7b3).run s = .ok (.RTYPE (r 14, r 13, r 15, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode7 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xfff78793).run s = .ok (.ITYPE (4095, r 15, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00f6f6b3).run s = .ok (.RTYPE (r 15, r 13, r 13, .AND)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode9 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00d63023).run s = .ok (.STORE (0, r 13, r 12, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00000513).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode11 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00008067).run s = .ok (.JALR (0, r 1, r 0)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (source : s.regs.get? .x13 = some data) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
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

private theorem frame1 (c : Context) : ProtectedFrame c.footprint c.p.entry (call1 c.p) :=
  frame_trans (frame_refl _ _) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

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

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (pc : Address) :
    ProtectedFrame c.footprint c.p.entry (put s .nextPC pc) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frame10 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (call10 c.p) :=
  frame_trans (frameStage c (frame9 c) _)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame11 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (call11 c.p) :=
  frame_trans (frame10 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem fetchWord (c : Context) {s : RAMMachine} (off : Nat) (hi : off ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 off))
    (base : isRVC (imageHalf off) = false) :
    (fetch ()).run s = .ok (.F_Base (BitVec.append (highHalf off) (imageHalf off))) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope off hi
  simpa [base] using fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code off hi) c.misa pc (c.codeAligned off hi)

private theorem readWord (c : Context) {s : RAMMachine} (src : regidx)
    (base address imm : Address)
    (allowed : address = c.p.actions ∨ address = c.p.actions + 16 ∨ address = c.p.reserveInput)
    (relation : base + imm = address)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits src).run s = .ok base s) :
    (vmem_read src imm 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping address 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have aligned : address.toNat % 8 = 0 := by
    rcases allowed with rfl | rfl | rfl
    · exact c.actionsAligned
    · simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide,
        Nat.add_mod, c.actionsAligned]
    · exact c.reserveAligned
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2
    (c.loadScope address allowed) (c.load address allowed)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked address allowed)
  rw [← relation] at unm ram aligned
  have read := registerWordRead src source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [relation] at read

private theorem execLoad0 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execLoad2 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 16 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 16 (r 10) (r 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execLoad4 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl


private theorem retireLinear (c : Context) (s after : RAMMachine) (off : Nat) (ins : instruction)
    (w : BitVec 32) (hi : off ∈ offsets)
    (noCompressed : isRVC (imageHalf off) = false)
    (encoding : BitVec.append (highHalf off) (imageHalf off) = w)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 off))
    (decoded : (encdec_backwards w).run s = .ok ins s)
    (effect : (executeSite ins).run (put s .nextPC (c.p.pc + BitVec.ofNat 64 off + 4#64)) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (c.p.pc + BitVec.ofNat 64 off + 4#64)) :
    (retireFetched executeSite).run s =
      .ok true (put after .PC (c.p.pc + BitVec.ofNat 64 off + 4#64)) := by
  have fetched := fetchWord c off hi frame pc noCompressed
  rw [encoding] at fetched
  exact retire_base executeSite w ins _ _ pc fetched decoded effect next

private theorem step1 (c : Context) :
    (retireFetched executeSite).run (c.p.entry) = .ok true (call1 c.p) := by
  have pc : (c.p.entry).regs.get? .PC = some (c.p.pc + 0#64) := by
    simp [advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (c.p.entry) .nextPC ((c.p.pc + 0#64) + 4#64)
  have pcNext : (c.p.pc + 0#64) + 4#64 = (c.p.pc + 4#64) := by bv_omega
  have pointer : staged.regs.get? .x10 = some c.p.actions := by
    simp [staged, advance, put, Std.ExtDHashMap.get?_insert, c.actionsReg]
  have source : (rX_bits (r 10)).run staged = .ok c.p.actions staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ pointer]
  have read := readWord c (r 10) c.p.actions c.p.actions 0 (Or.inl rfl)
    (by simp) (frameStage c (frame_refl _ _) _) source
  rw [← c.size] at read
  have step := retireLinear c (c.p.entry) (put staged .x13 c.p.size) 0 (.LOAD (0, r 10, r 13, false, 8)) 0x00053683
    (by decide) (by decide +kernel) (by decide +kernel) (frame_refl _ _) pc
    (decode0 _ (landing_disabled c (frame_refl _ _))) (execLoad0 staged c.p.size read)
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call1, advance, pcNext] using step

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4#64) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 4#64) + 4#64)
  have pcNext : (c.p.pc + 4#64) + 4#64 = (c.p.pc + 8#64) := by bv_omega
  have val13 : staged.regs.get? .x13 = some c.p.size := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok c.p.size staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val13]
  have effect : (executeSite (.ITYPE (4072, r 13, r 13, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (c.p.size - 24#64)) := by
    change (execute_ITYPE 4072 (r 13) (r 13) .ADDI).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read13]
    have word : c.p.size + 0xffffffffffffffe8#64 = c.p.size - 24#64 := by bv_omega
    rw [show sign_extend (m := 64) (4072 : BitVec 12) = 0xffffffffffffffe8#64 from rfl, word]
    rfl
  have step := retireLinear c (call1 c.p) (put staged .x13 (c.p.size - 24#64)) 4 (.ITYPE (4072, r 13, r 13, .ADDI)) 0xfe868693
    (by decide) (by decide +kernel) (by decide +kernel) (frame1 c) pc
    (decode1 _ (landing_disabled c (frame1 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call2, advance, pcNext] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 8#64) := by
    simp [call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call2 c.p) .nextPC ((c.p.pc + 8#64) + 4#64)
  have pcNext : (c.p.pc + 8#64) + 4#64 = (c.p.pc + 12#64) := by bv_omega
  have pointer : staged.regs.get? .x10 = some c.p.actions := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.actionsReg]
  have source : (rX_bits (r 10)).run staged = .ok c.p.actions staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ pointer]
  have read := readWord c (r 10) c.p.actions (c.p.actions + 16#64) 16 (Or.inr (Or.inl rfl))
    (by simp) (frameStage c (frame2 c) _) source
  rw [← c.count] at read
  have step := retireLinear c (call2 c.p) (put staged .x14 c.p.count) 8 (.LOAD (16, r 10, r 14, false, 8)) 0x01053703
    (by decide) (by decide +kernel) (by decide +kernel) (frame2 c) pc
    (decode2 _ (landing_disabled c (frame2 c))) (execLoad2 staged c.p.count read)
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call3, advance, pcNext] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 12#64) := by
    simp [call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 12#64) + 4#64)
  have pcNext : (c.p.pc + 12#64) + 4#64 = (c.p.pc + 16#64) := by bv_omega
  have val13 : staged.regs.get? .x13 = some (c.p.size - 24#64) := by
    simp [staged, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (c.p.size - 24#64) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val13]
  have val14 : staged.regs.get? .x14 = some c.p.count := by
    simp [staged, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read14 : (rX_bits (r 14)).run staged = .ok c.p.count staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ val14]
  have effect : (executeSite (.RTYPE (r 14, r 13, r 13, .SUB))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (remaining c.p)) := by
    change (execute_RTYPE (r 14) (r 13) (r 13) .SUB).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read14]
    rfl
  have step := retireLinear c (call3 c.p) (put staged .x13 (remaining c.p)) 12 (.RTYPE (r 14, r 13, r 13, .SUB)) 0x40e686b3
    (by decide) (by decide +kernel) (by decide +kernel) (frame3 c) pc
    (decode3 _ (landing_disabled c (frame3 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, pcNext] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 16#64) := by
    simp [call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call4 c.p) .nextPC ((c.p.pc + 16#64) + 4#64)
  have pcNext : (c.p.pc + 16#64) + 4#64 = (c.p.pc + 20#64) := by bv_omega
  have pointer : staged.regs.get? .x11 = some c.p.reserveInput := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.reserveReg]
  have source : (rX_bits (r 11)).run staged = .ok c.p.reserveInput staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ pointer]
  have read := readWord c (r 11) c.p.reserveInput c.p.reserveInput 0 (Or.inr (Or.inr rfl))
    (by simp) (frameStage c (frame4 c) _) source
  rw [← c.reserve] at read
  have step := retireLinear c (call4 c.p) (put staged .x14 c.p.reserve) 16 (.LOAD (0, r 11, r 14, false, 8)) 0x0005b703
    (by decide) (by decide +kernel) (by decide +kernel) (frame4 c) pc
    (decode4 _ (landing_disabled c (frame4 c))) (execLoad4 staged c.p.reserve read)
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, pcNext] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 20#64) := by
    simp [call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 20#64) + 4#64)
  have pcNext : (c.p.pc + 20#64) + 4#64 = (c.p.pc + 24#64) := by bv_omega
  have val13 : staged.regs.get? .x13 = some (remaining c.p) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (remaining c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val13]
  have val14 : staged.regs.get? .x14 = some c.p.reserve := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read14 : (rX_bits (r 14)).run staged = .ok c.p.reserve staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ val14]
  have effect : (executeSite (.RTYPE (r 14, r 13, r 15, .SLTU))).run staged =
      .ok (.Retire_Success ()) (put staged .x15 (underflow c.p)) := by
    change (execute_RTYPE (r 14) (r 13) (r 15) .SLTU).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read14]
    by_cases h : (remaining c.p).toNat < c.p.reserve.toNat <;>
      simp [zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, underflow, h] <;> rfl
  have step := retireLinear c (call5 c.p) (put staged .x15 (underflow c.p)) 20 (.RTYPE (r 14, r 13, r 15, .SLTU)) 0x00e6b7b3
    (by decide) (by decide +kernel) (by decide +kernel) (frame5 c) pc
    (decode5 _ (landing_disabled c (frame5 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, pcNext] using step

private theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 24#64) := by
    simp [call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call6 c.p) .nextPC ((c.p.pc + 24#64) + 4#64)
  have pcNext : (c.p.pc + 24#64) + 4#64 = (c.p.pc + 28#64) := by bv_omega
  have val13 : staged.regs.get? .x13 = some (remaining c.p) := by
    simp [staged, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (remaining c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val13]
  have val14 : staged.regs.get? .x14 = some c.p.reserve := by
    simp [staged, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read14 : (rX_bits (r 14)).run staged = .ok c.p.reserve staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ val14]
  have effect : (executeSite (.RTYPE (r 14, r 13, r 13, .SUB))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (remaining c.p - c.p.reserve)) := by
    change (execute_RTYPE (r 14) (r 13) (r 13) .SUB).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read14]
    rfl
  have step := retireLinear c (call6 c.p) (put staged .x13 (remaining c.p - c.p.reserve)) 24 (.RTYPE (r 14, r 13, r 13, .SUB)) 0x40e686b3
    (by decide) (by decide +kernel) (by decide +kernel) (frame6 c) pc
    (decode3 _ (landing_disabled c (frame6 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, advance, pcNext] using step

private theorem step8 (c : Context) :
    (retireFetched executeSite).run (call7 c.p) = .ok true (call8 c.p) := by
  have pc : (call7 c.p).regs.get? .PC = some (c.p.pc + 28#64) := by
    simp [call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call7 c.p) .nextPC ((c.p.pc + 28#64) + 4#64)
  have pcNext : (c.p.pc + 28#64) + 4#64 = (c.p.pc + 32#64) := by bv_omega
  have val15 : staged.regs.get? .x15 = some (underflow c.p) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read15 : (rX_bits (r 15)).run staged = .ok (underflow c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ val15]
  have effect : (executeSite (.ITYPE (4095, r 15, r 15, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x15 (underflow c.p + 0xffffffffffffffff#64)) := by
    change (execute_ITYPE 4095 (r 15) (r 15) .ADDI).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read15]
    rfl
  have step := retireLinear c (call7 c.p) (put staged .x15 (underflow c.p + 0xffffffffffffffff#64)) 28 (.ITYPE (4095, r 15, r 15, .ADDI)) 0xfff78793
    (by decide) (by decide +kernel) (by decide +kernel) (frame7 c) pc
    (decode7 _ (landing_disabled c (frame7 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call8, advance, pcNext] using step

private theorem step9 (c : Context) :
    (retireFetched executeSite).run (call8 c.p) = .ok true (call9 c.p) := by
  have pc : (call8 c.p).regs.get? .PC = some (c.p.pc + 32#64) := by
    simp [call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call8 c.p) .nextPC ((c.p.pc + 32#64) + 4#64)
  have pcNext : (c.p.pc + 32#64) + 4#64 = (c.p.pc + 36#64) := by bv_omega
  have val13 : staged.regs.get? .x13 = some (remaining c.p - c.p.reserve) := by
    simp [staged, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (remaining c.p - c.p.reserve) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val13]
  have val15 : staged.regs.get? .x15 = some (underflow c.p + 0xffffffffffffffff#64) := by
    simp [staged, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read15 : (rX_bits (r 15)).run staged = .ok (underflow c.p + 0xffffffffffffffff#64) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ val15]
  have effect : (executeSite (.RTYPE (r 15, r 13, r 13, .AND))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (value c.p)) := by
    change (execute_RTYPE (r 15) (r 13) (r 13) .AND).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read15]
    rfl
  have step := retireLinear c (call8 c.p) (put staged .x13 (value c.p)) 32 (.RTYPE (r 15, r 13, r 13, .AND)) 0x00f6f6b3
    (by decide) (by decide +kernel) (by decide +kernel) (frame8 c) pc
    (decode8 _ (landing_disabled c (frame8 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call9, advance, pcNext] using step

private theorem step10 (c : Context) :
    (retireFetched executeSite).run (call9 c.p) = .ok true (call10 c.p) := by
  have pc : (call9 c.p).regs.get? .PC = some (c.p.pc + 36#64) := by
    simp [call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call9 c.p) .nextPC ((c.p.pc + 36#64) + 4#64)
  have pcNext : (c.p.pc + 36#64) + 4#64 = (c.p.pc + 40#64) := by bv_omega
  have pointer : staged.regs.get? .x12 = some c.p.output := by
    simp [staged, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have data : staged.regs.get? .x13 = some (value c.p) := by
    simp [staged, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame9 c) _) c.output
  have effect : (executeSite (.STORE (0, r 13, r 12, 8))).run staged =
      .ok (.Retire_Success ()) (patchWord staged c.p.physical (value c.p)) :=
    store64_mapped staged _ _ _ lease c.outputAligned pointer data
  have step := retireLinear c (call9 c.p) (patchWord staged c.p.physical (value c.p)) 36 (.STORE (0, r 13, r 12, 8)) 0x00d63023
    (by decide) (by decide +kernel) (by decide +kernel) (frame9 c) pc
    (decode9 _ (landing_disabled c (frame9 c))) effect
    (by simp [patchWord, patchRAM, staged, put, Std.ExtDHashMap.get?_insert,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide])
  simpa only [staged, call10, advance, pcNext] using step

private theorem step11 (c : Context) :
    (retireFetched executeSite).run (call10 c.p) = .ok true (call11 c.p) := by
  have pc : (call10 c.p).regs.get? .PC = some (c.p.pc + 40#64) := by
    simp [call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call10 c.p) .nextPC ((c.p.pc + 40#64) + 4#64)
  have pcNext : (c.p.pc + 40#64) + 4#64 = (c.p.pc + 44#64) := by bv_omega
  have effect : (executeSite (.ITYPE (0, r 0, r 10, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x10 0) := by
    change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run staged = _
    rfl
  have step := retireLinear c (call10 c.p) (put staged .x10 0) 40 (.ITYPE (0, r 0, r 10, .ADDI)) 0x00000513
    (by decide) (by decide +kernel) (by decide +kernel) (frame10 c) pc
    (decode10 _ (landing_disabled c (frame10 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call11, advance, pcNext] using step

private theorem step12 (c : Context) :
    (retireFetched executeSite).run (call11 c.p) = .ok true (call12 c.p) := by
  have pc : (call11 c.p).regs.get? .PC = some (c.p.pc + 44#64) := by
    simp [call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call11 c.p) .nextPC ((c.p.pc + 44#64) + 4#64)
  have pcNext : (c.p.pc + 44#64) + 4#64 = (c.p.pc + 48#64) := by bv_omega
  have stagedFrame := frameStage c (frame11 c) ((c.p.pc + 44#64) + 4#64)
  have atLink : staged.regs.get? .x1 = some c.p.target :=
    (stagedFrame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 44#64) + 4#64) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have effect : (executeSite (.JALR (0, r 1, r 0))).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC c.p.target) :=
    run_link_return _ _ _ atLink atNext c.targetAligned (zca_of_frame stagedFrame c.misa)
      (landing_disabled c stagedFrame)
  have fetched := fetchWord c 44 (by decide) (frame11 c) pc (by decide +kernel)
  have word : BitVec.append (highHalf 44) (imageHalf 44) = 0x00008067 := by decide +kernel
  rw [word] at fetched
  have step := retire_base executeSite 0x00008067 (.JALR (0, r 1, r 0)) (c.p.pc + 44#64) c.p.target pc fetched
    (decode11 _ (landing_disabled c (frame11 c))) effect (by simp [put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call12, pcNext] using step

private theorem runPrefixes (c : Context) :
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
    (retireSteps 12).run c.p.entry = .ok true (call12 c.p) := by
  simp only [retireSteps, run_bind, run_pure, if_true, and_self,
    step1 c, step2 c, step3 c, step4 c, step5 c, step6 c,
    step7 c, step8 c, step9 c, step10 c, step11 c, step12 c]

open Quic.Put24.Contract Quic.Room.Registered

private theorem value_reference (c : Context) : value c.p = word c.p.size c.p.count c.p.reserve := by
  have result := machine_subtractions c.p.size c.p.count c.p.reserve c.header c.packed
  change (if (remaining c.p).toNat < c.p.reserve.toNat then 0 else
    remaining c.p - c.p.reserve) = _ at result
  rw [← result]
  by_cases h : (remaining c.p).toNat < c.p.reserve.toNat
  · simp only [value, underflow, if_pos h]
    change ((remaining c.p - c.p.reserve) &&& (1#64 + 0xffffffffffffffff#64)) = 0#64
    rw [show 1#64 + 0xffffffffffffffff#64 = 0#64 by decide, BitVec.and_zero]
  · simp only [value, underflow, if_neg h, BitVec.zero_add]
    exact BitVec.and_allOnes

private def finalState (s : State) : State := ⟨s.context, call12 s.context.p⟩

private theorem patchWord_memory (s t : RAMMachine) (h : s.mem = t.mem)
    (address data : Address) : (patchWord s address data).mem = (patchWord t address data).mem := by
  have loop (xs : List Nat) (a b : RAMMachine) (same : a.mem = b.mem) :
      (xs.foldl (fun q i => patchRAM q (address + BitVec.ofNat 64 i)
        ((data >>> (8 * i)).setWidth 8)) a).mem =
      (xs.foldl (fun q i => patchRAM q (address + BitVec.ofNat 64 i)
        ((data >>> (8 * i)).setWidth 8)) b).mem := by
    induction xs generalizing a b with
    | nil => exact same
    | cons i rest ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [patchRAM, same]
  exact loop _ s t h

private theorem patchWord_regs (s : RAMMachine) (address data : Address) :
    (patchWord s address data).regs = s.regs := by
  have loop (xs : List Nat) (a : RAMMachine) :
      (xs.foldl (fun q i => patchRAM q (address + BitVec.ofNat 64 i)
        ((data >>> (8 * i)).setWidth 8)) a).regs = a.regs := by
    induction xs generalizing a with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rfl
  exact loop _ s

private theorem advance_preserves_reg (s : RAMMachine) (a : Address) (dst reg : Register)
    (word : RegisterType dst) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (d : reg ≠ dst) :
    (advance s a dst word).regs.get? reg = s.regs.get? reg := by
  simp [advance, put, Std.ExtDHashMap.get?_insert, Ne.symm pc, Ne.symm next, Ne.symm d]

private theorem put_memory (s : RAMMachine) (dst : Register) (v : RegisterType dst) :
    (put s dst v).mem = s.mem := rfl

private theorem advance_memory (s : RAMMachine) (pc : Address) (dst : Register) (v : RegisterType dst) :
    (advance s pc dst v).mem = s.mem := rfl

private theorem preStore_memory (p : CallState) :
    (put (call9 p) .nextPC (p.pc + 40)).mem = p.entry.mem := by
  simp only [put_memory, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance_memory]

private theorem link_return_memory (s : RAMMachine) (next target : Address) :
    (put (put (put s .nextPC next) .nextPC target) .PC target).mem = s.mem := rfl

private theorem ret_memory (p : CallState) :
    (call12 p).mem = (patchWord (put (call9 p) .nextPC (p.pc + 40)) p.physical (value p)).mem :=
  calc
    (call12 p).mem = (call11 p).mem :=
      link_return_memory (call11 p) (p.pc + 48) p.target
    _ = (call10 p).mem := advance_memory (call10 p) (p.pc + 44) .x10 0
    _ = (patchWord (put (call9 p) .nextPC (p.pc + 40)) p.physical (value p)).mem :=
      put_memory _ .PC (p.pc + 40)

private theorem call12_memory (c : Context) : (call12 c.p).mem =
    (patchWord c.p.entry c.p.physical (word c.p.size c.p.count c.p.reserve)).mem := by
  exact (ret_memory c.p).trans
    ((patchWord_memory _ _ (preStore_memory c.p) _ _).trans
      (congrArg (fun w => (patchWord c.p.entry c.p.physical w).mem) (value_reference c)))

private theorem inputWord (s : State) :
    registered.word s = word s.context.p.size s.context.p.count s.context.p.reserve := by
  change word (mappedBytes s.context.mapping s.context.p.actions 8)
    (mappedBytes s.context.mapping (s.context.p.actions + 16#64) 8)
    (mappedBytes s.context.mapping s.context.p.reserveInput 8) = _
  rw [← s.context.size, ← s.context.count, ← s.context.reserve]

private theorem finalMem_eq {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    (finalState s).machine.mem =
      (patchWord s.machine s.context.p.physical (registered.word s)).mem := by
  rw [h.initial, inputWord]
  exact call12_memory s.context

private theorem output_of_memory (s t : State)
    (stored : t.machine.mem = (patchWord s.machine s.context.p.physical (registered.word s)).mem) :
    registered.Output s t := by
  refine ⟨stored, ?_⟩
  intro i hi
  change t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]? =
    some (((registered.word s) >>> (8 * i)).setWidth 8)
  rw [stored]
  exact patchWord_byte _ _ _ i hi

private theorem finalMem {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    registered.Output s (finalState s) :=
  output_of_memory s (finalState s) (finalMem_eq h)

private theorem finalStatus (s : State) : registered.status (finalState s) = some 0 := by
  simp [registered, finalState, call12, call11, advance, put, Std.ExtDHashMap.get?_insert]

private theorem call12_register (p : CallState) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (status : reg ≠ .x10)
    (tmp1 : reg ≠ .x13) (tmp2 : reg ≠ .x14) (tmp3 : reg ≠ .x15) :
    (call12 p).regs.get? reg = p.entry.regs.get? reg := by
  have tail : (call12 p).regs.get? reg = (call11 p).regs.get? reg := by
    simp [call12, put, Std.ExtDHashMap.get?_insert, Ne.symm pc, Ne.symm next]
  have stored : (call10 p).regs.get? reg = (call9 p).regs.get? reg := by
    simp [call10, put, Std.ExtDHashMap.get?_insert, Ne.symm pc, Ne.symm next, patchWord_regs]
  calc
    (call12 p).regs.get? reg = (call11 p).regs.get? reg := tail
    _ = (call10 p).regs.get? reg :=
      advance_preserves_reg (call10 p) (p.pc + 44) .x10 reg 0 pc next status
    _ = (call9 p).regs.get? reg := stored
    _ = (call8 p).regs.get? reg :=
      advance_preserves_reg (call8 p) (p.pc + 36) .x13 reg (value p) pc next tmp1
    _ = (call7 p).regs.get? reg :=
      advance_preserves_reg (call7 p) (p.pc + 32) .x15 reg _ pc next tmp3
    _ = (call6 p).regs.get? reg :=
      advance_preserves_reg (call6 p) (p.pc + 28) .x13 reg _ pc next tmp1
    _ = (call5 p).regs.get? reg :=
      advance_preserves_reg (call5 p) (p.pc + 24) .x15 reg _ pc next tmp3
    _ = (call4 p).regs.get? reg :=
      advance_preserves_reg (call4 p) (p.pc + 20) .x14 reg _ pc next tmp2
    _ = (call3 p).regs.get? reg :=
      advance_preserves_reg (call3 p) (p.pc + 16) .x13 reg _ pc next tmp1
    _ = (call2 p).regs.get? reg :=
      advance_preserves_reg (call2 p) (p.pc + 12) .x14 reg _ pc next tmp2
    _ = (call1 p).regs.get? reg :=
      advance_preserves_reg (call1 p) (p.pc + 8) .x13 reg _ pc next tmp1
    _ = p.entry.regs.get? reg :=
      advance_preserves_reg p.entry (p.pc + 4) .x13 reg _ pc next tmp1


private theorem final_pc (p : CallState) :
    (call12 p).regs.get? .PC = some p.target := by
  simp [call12, put]

private theorem finalReturn {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    registered.returned load s (finalState s) := by
  refine ⟨(final_pc s.context.p).trans (congrArg some h.link), ?_⟩
  intro reg pc next status tmp1 tmp2 tmp3
  change (call12 s.context.p).regs.get? reg = s.machine.regs.get? reg
  rw [h.initial]
  exact call12_register s.context.p reg pc next status tmp1 tmp2 tmp3


def fixedTrace (k : Key) : List TraceEvent :=
  [(k.entry, some (k.actions, 8), none),
   (k.entry + 4, none, none),
   (k.entry + 8, some (k.actions + 16, 8), none),
   (k.entry + 12, none, none),
   (k.entry + 16, some (k.reserve, 8), none),
   (k.entry + 20, none, none),
   (k.entry + 24, none, none),
   (k.entry + 28, none, none),
   (k.entry + 32, none, none),
   (k.entry + 36, none, some (k.output, 8)),
   (k.entry + 40, none, none),
   (k.entry + 44, none, none)]

private theorem trace_fixed {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    observedTrace s = fixedTrace (registered.publicKey load s) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,_⟩ := runPrefixes s.context
  have start : (retireSteps 0).run s.context.p.entry = .ok true s.context.p.entry := rfl
  simp [observedTrace, List.range_succ, observedReg, observedPC, fixedTrace, registered,
    h.initial, ← h.atEntry, start, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
    call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1,
    advance, put, Std.ExtDHashMap.get?_insert, s.context.pc, s.context.actionsReg,
    s.context.reserveReg, s.context.outputReg]

private theorem footprint {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    registered.Access load s (observedTrace s) := by
  rw [trace_fixed h]
  refine ⟨rfl, rfl, ?_⟩
  have bound : load.actualEntry.toNat + 48 ≤ 2 ^ 64 := by
    rw [← h.atEntry]
    exact s.context.codeExtent
  have address (n : Nat) (hn : n < 48) :
      (load.actualEntry + BitVec.ofNat 64 n).toNat = load.actualEntry.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have fits (n : Nat) (limit : n + 4 ≤ 48) :
      Fits ⟨load.actualEntry, 48⟩ ⟨.fetch, load.actualEntry + BitVec.ofNat 64 n, 4⟩ := by
    simp only [Fits, address n (by omega)]
    omega
  intro event member
  simp only [registered, fixedTrace, List.map_cons, List.map_nil, List.mem_cons,
    List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using fits 0 (by decide)
  · exact fits 4 (by decide)
  · exact fits 8 (by decide)
  · exact fits 12 (by decide)
  · exact fits 16 (by decide)
  · exact fits 20 (by decide)
  · exact fits 24 (by decide)
  · exact fits 28 (by decide)
  · exact fits 32 (by decide)
  · exact fits 36 (by decide)
  · exact fits 40 (by decide)
  · exact fits 44 (by decide)

private theorem replay {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    (retireSteps 12).run s.machine = .ok true (finalState s).machine := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,run⟩ := runPrefixes s.context
  rw [h.initial]
  exact run

private theorem deterministic {load : Load .linuxRV} {s t : State} {events : List TraceEvent}
    (h : LoadedEntry load s) (fetched : registered.fetched load s events t) :
    finalState s = t := by
  have machineEqual : (finalState s).machine = t.machine := by
    have same := (replay h).symm.trans fetched.2.1
    exact EStateM.Result.ok.inj same |>.2
  cases t
  simp_all [finalState, registered]

theorem linux_equal : LinuxExpected := by
  apply equal_of_execution
  · constructor
    · intro load s h
      exact ⟨observedTrace s, finalState s, rfl, replay h, rfl⟩
    · intro load s events t h fetched
      rw [fetched.2.2, trace_fixed h]
      change 12 ≤ 12
      decide
  · intro load s events t h fetched
    obtain rfl := deterministic h fetched
    exact finalStatus s
  · intro load s events t h fetched
    obtain rfl := deterministic h fetched
    exact finalMem h
  · intro load s events t h fetched
    rw [fetched.2.2]
    exact footprint h
  · intro load s events t h fetched
    obtain rfl := deterministic h fetched
    exact finalReturn h
  · intro load s alt es alternate t u h ha run alternateRun key
    have same : es = alternate := by
      rw [run.2.2, alternateRun.2.2, trace_fixed h, trace_fixed ha, key]
    exact ⟨same, congrArg (registered.fetches load) same⟩

end Quic.Room.RISCV64
