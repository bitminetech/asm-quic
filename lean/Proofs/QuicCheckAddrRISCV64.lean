import Requirements.QuicCheckAddrRISCV64Equal
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM
import Proofs.QuicCheckAddrReference
import Proofs.QuicCheckAddrContract

noncomputable section
namespace Quic.CheckAddr.RISCV64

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
    (encdec_backwards 0x00053603).run s = .ok (.LOAD (0, r 10, r 12, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode1 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xffd67613).run s = .ok (.ITYPE (4093, r 12, r 12, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00464613).run s = .ok (.ITYPE (4, r 12, r 12, .XORI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode3 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00853683).run s = .ok (.LOAD (8, r 10, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0106d693).run s = .ok (.SHIFTIOP (16, r 13, r 13, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode5 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00d66633).run s = .ok (.RTYPE (r 13, r 12, r 12, .OR)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00163613).run s = .ok (.ITYPE (1, r 12, r 12, .SLTIU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode7 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00c5b023).run s = .ok (.STORE (0, r 12, r 11, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00000513).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode9 (s : RAMMachine)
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

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (pc : Address) :
    ProtectedFrame c.footprint c.p.entry (put s .nextPC pc) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frame8 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (call8 c.p) :=
  frame_trans (frameStage c (frame7 c) _)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame9 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (call9 c.p) :=
  frame_trans (frame8 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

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
    (allowed : address = c.p.input ∨ address = c.p.input + 8)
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
    rcases allowed with rfl | rfl
    · exact c.inputAligned
    · simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide,
        Nat.add_mod, c.inputAligned]
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2
    (c.loadScope address allowed) (c.load address allowed)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked address allowed)
  rw [← relation] at unm ram aligned
  have read := registerWordRead src source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [relation] at read

private theorem execLoad0 (s : RAMMachine) (data : BitVec 64)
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

private theorem execLoad3 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 8 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 8 (r 10) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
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
  have at10 : staged.regs.get? .x10 = some (c.p.input) := by
    simp [staged, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg]
  have read10 : (rX_bits (r 10)).run staged = .ok (c.p.input) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ at10]
  have read := readWord c (r 10) c.p.input (c.p.input + 0#64) 0 (Or.inl (by simp))
    rfl (frameStage c (frame_refl _ _) _) read10
  simp only [BitVec.add_zero] at read
  rw [← c.family] at read
  have effect := execLoad0 staged c.p.family (by
    simpa only [staged, BitVec.add_zero] using read)
  have step := retireLinear c (c.p.entry) (put staged .x12 (c.p.family)) 0
    (.LOAD (0, r 10, r 12, false, 8)) 0x00053603 (by decide) (by decide +kernel) (by decide +kernel) (frame_refl _ _) pc
    (decode0 _ (landing_disabled c (frame_refl _ _))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call1, advance, pcNext] using step

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4#64) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 4#64) + 4#64)
  have pcNext : (c.p.pc + 4#64) + 4#64 = (c.p.pc + 8#64) := by bv_omega
  have at12 : staged.regs.get? .x12 = some (c.p.family) := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read12 : (rX_bits (r 12)).run staged = .ok (c.p.family) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ at12]
  have effect : (executeSite (.ITYPE (4093, r 12, r 12, .ANDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (maskedFamily c.p)) := by
    change (execute_ITYPE 4093 (r 12) (r 12) .ANDI).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read12]
    rfl
  have step := retireLinear c (call1 c.p) (put staged .x12 (maskedFamily c.p)) 4
    (.ITYPE (4093, r 12, r 12, .ANDI)) 0xffd67613 (by decide) (by decide +kernel) (by decide +kernel) (frame1 c) pc
    (decode1 _ (landing_disabled c (frame1 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call2, advance, pcNext] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 8#64) := by
    simp [call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call2 c.p) .nextPC ((c.p.pc + 8#64) + 4#64)
  have pcNext : (c.p.pc + 8#64) + 4#64 = (c.p.pc + 12#64) := by bv_omega
  have at12 : staged.regs.get? .x12 = some (maskedFamily c.p) := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read12 : (rX_bits (r 12)).run staged = .ok (maskedFamily c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ at12]
  have effect : (executeSite (.ITYPE (4, r 12, r 12, .XORI))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (checkFamily c.p)) := by
    change (execute_ITYPE 4 (r 12) (r 12) .XORI).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read12]
    rfl
  have step := retireLinear c (call2 c.p) (put staged .x12 (checkFamily c.p)) 8
    (.ITYPE (4, r 12, r 12, .XORI)) 0x00464613 (by decide) (by decide +kernel) (by decide +kernel) (frame2 c) pc
    (decode2 _ (landing_disabled c (frame2 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call3, advance, pcNext] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 12#64) := by
    simp [call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 12#64) + 4#64)
  have pcNext : (c.p.pc + 12#64) + 4#64 = (c.p.pc + 16#64) := by bv_omega
  have at10 : staged.regs.get? .x10 = some (c.p.input) := by
    simp [staged, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.inputReg]
  have read10 : (rX_bits (r 10)).run staged = .ok (c.p.input) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ at10]
  have read := readWord c (r 10) c.p.input (c.p.input + 8#64) 8 (Or.inr rfl)
    rfl (frameStage c (frame3 c) _) read10
  rw [← c.port] at read
  have effect := execLoad3 staged c.p.port read
  have step := retireLinear c (call3 c.p) (put staged .x13 (c.p.port)) 12
    (.LOAD (8, r 10, r 13, false, 8)) 0x00853683 (by decide) (by decide +kernel) (by decide +kernel) (frame3 c) pc
    (decode3 _ (landing_disabled c (frame3 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, pcNext] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 16#64) := by
    simp [call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call4 c.p) .nextPC ((c.p.pc + 16#64) + 4#64)
  have pcNext : (c.p.pc + 16#64) + 4#64 = (c.p.pc + 20#64) := by bv_omega
  have at13 : staged.regs.get? .x13 = some (c.p.port) := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (c.p.port) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ at13]
  have effect : (executeSite (.SHIFTIOP (16, r 13, r 13, .SRLI))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (checkPort c.p)) := by
    change (execute_SHIFTIOP 16 (r 13) (r 13) .SRLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read13]
    rfl
  have step := retireLinear c (call4 c.p) (put staged .x13 (checkPort c.p)) 16
    (.SHIFTIOP (16, r 13, r 13, .SRLI)) 0x0106d693 (by decide) (by decide +kernel) (by decide +kernel) (frame4 c) pc
    (decode4 _ (landing_disabled c (frame4 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, pcNext] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 20#64) := by
    simp [call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 20#64) + 4#64)
  have pcNext : (c.p.pc + 20#64) + 4#64 = (c.p.pc + 24#64) := by bv_omega
  have at12 : staged.regs.get? .x12 = some (checkFamily c.p) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read12 : (rX_bits (r 12)).run staged = .ok (checkFamily c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ at12]
  have at13 : staged.regs.get? .x13 = some (checkPort c.p) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (checkPort c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ at13]
  have effect : (executeSite (.RTYPE (r 13, r 12, r 12, .OR))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (combined c.p)) := by
    change (execute_RTYPE (r 13) (r 12) (r 12) .OR).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read12, read13]
    rfl
  have step := retireLinear c (call5 c.p) (put staged .x12 (combined c.p)) 20
    (.RTYPE (r 13, r 12, r 12, .OR)) 0x00d66633 (by decide) (by decide +kernel) (by decide +kernel) (frame5 c) pc
    (decode5 _ (landing_disabled c (frame5 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, pcNext] using step

private theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 24#64) := by
    simp [call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call6 c.p) .nextPC ((c.p.pc + 24#64) + 4#64)
  have pcNext : (c.p.pc + 24#64) + 4#64 = (c.p.pc + 28#64) := by bv_omega
  have at12 : staged.regs.get? .x12 = some (combined c.p) := by
    simp [staged, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read12 : (rX_bits (r 12)).run staged = .ok (combined c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ at12]
  have effect : (executeSite (.ITYPE (1, r 12, r 12, .SLTIU))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (value c.p)) := by
    change (execute_ITYPE 1 (r 12) (r 12) .SLTIU).run staged = _
    simp only [execute_ITYPE, run_bind, run_pure, read12]
    have comparison : zero_extend (m := 64) (bool_to_bit (zopz0zI_u (combined c.p) 1)) =
        (if combined c.p = 0 then 1 else 0) := by
      by_cases zero : combined c.p = 0
      · rw [zero]
        decide +kernel
      · have bits : (combined c.p).toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
        have large : ¬ ((combined c.p).toNat < 1) := by omega
        have off : zopz0zI_u (combined c.p) 1 = false := by
          unfold zopz0zI_u
          rw [Bool.eq_false_iff]
          change decide (Int.ofNat (combined c.p).toNat < 1) ≠ true
          intro equal
          have impossible : Int.ofNat (combined c.p).toNat < Int.ofNat 1 := of_decide_eq_true equal
          exact large (Int.ofNat_lt.mp impossible)
        rw [if_neg zero, off]
        rfl
    rw [show sign_extend (m := 64) (1 : BitVec 12) = (1 : Address) by decide +kernel]
    rw [comparison]
    rfl
  have step := retireLinear c (call6 c.p) (put staged .x12 (value c.p)) 24
    (.ITYPE (1, r 12, r 12, .SLTIU)) 0x00163613 (by decide) (by decide +kernel) (by decide +kernel) (frame6 c) pc
    (decode6 _ (landing_disabled c (frame6 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, advance, pcNext] using step

private theorem step8 (c : Context) :
    (retireFetched executeSite).run (call7 c.p) = .ok true (call8 c.p) := by
  have pc : (call7 c.p).regs.get? .PC = some (c.p.pc + 28#64) := by
    simp [call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call7 c.p) .nextPC ((c.p.pc + 28#64) + 4#64)
  have pcNext : (c.p.pc + 28#64) + 4#64 = (c.p.pc + 32#64) := by bv_omega
  have pointer : staged.regs.get? .x11 = some c.p.output := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have data : staged.regs.get? .x12 = some (value c.p) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame7 c) _) c.output
  have effect : (executeSite (.STORE (0, r 12, r 11, 8))).run staged =
      .ok (.Retire_Success ()) (patchWord staged c.p.physical (value c.p)) :=
    store64_mapped staged _ _ _ lease c.outputAligned pointer data
  have step := retireLinear c (call7 c.p) (patchWord staged c.p.physical (value c.p)) 28 (.STORE (0, r 12, r 11, 8)) 0x00c5b023
    (by decide) (by decide +kernel) (by decide +kernel) (frame7 c) pc
    (decode7 _ (landing_disabled c (frame7 c))) effect
    (by simp [patchWord, patchRAM, staged, put, Std.ExtDHashMap.get?_insert,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide])
  simpa only [staged, call8, advance, pcNext] using step

private theorem step9 (c : Context) :
    (retireFetched executeSite).run (call8 c.p) = .ok true (call9 c.p) := by
  have pc : (call8 c.p).regs.get? .PC = some (c.p.pc + 32#64) := by
    simp [call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call8 c.p) .nextPC ((c.p.pc + 32#64) + 4#64)
  have pcNext : (c.p.pc + 32#64) + 4#64 = (c.p.pc + 36#64) := by bv_omega
  have effect : (executeSite (.ITYPE (0, r 0, r 10, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x10 (0)) := by
    change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run staged = _
    rfl
  have step := retireLinear c (call8 c.p) (put staged .x10 (0)) 32
    (.ITYPE (0, r 0, r 10, .ADDI)) 0x00000513 (by decide) (by decide +kernel) (by decide +kernel) (frame8 c) pc
    (decode8 _ (landing_disabled c (frame8 c))) effect
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call9, advance, pcNext] using step

private theorem step10 (c : Context) :
    (retireFetched executeSite).run (call9 c.p) = .ok true (call10 c.p) := by
  have pc : (call9 c.p).regs.get? .PC = some (c.p.pc + 36#64) := by
    simp [call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.pc]
  let staged := put (call9 c.p) .nextPC ((c.p.pc + 36#64) + 4#64)
  have pcNext : (c.p.pc + 36#64) + 4#64 = (c.p.pc + 40#64) := by bv_omega
  have stagedFrame := frameStage c (frame9 c) ((c.p.pc + 36#64) + 4#64)
  have atLink : staged.regs.get? .x1 = some c.p.target :=
    (stagedFrame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 36#64) + 4#64) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have effect : (executeSite (.JALR (0, r 1, r 0))).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC c.p.target) :=
    run_link_return _ _ _ atLink atNext c.targetAligned (zca_of_frame stagedFrame c.misa)
      (landing_disabled c stagedFrame)
  have fetched := fetchWord c 36 (by decide) (frame9 c) pc (by decide +kernel)
  have word : BitVec.append (highHalf 36) (imageHalf 36) = 0x00008067 := by decide +kernel
  rw [word] at fetched
  have step := retire_base executeSite 0x00008067 (.JALR (0, r 1, r 0)) (c.p.pc + 36#64) c.p.target pc fetched
    (decode9 _ (landing_disabled c (frame9 c))) effect (by simp [put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call10, pcNext] using step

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
    (retireSteps 10).run c.p.entry = .ok true (call10 c.p) := by
  simp only [retireSteps, run_bind, run_pure, if_true, and_self,
    step1 c, step2 c, step3 c, step4 c, step5 c, step6 c, step7 c, step8 c, step9 c, step10 c]

open Quic.Put24.Contract Quic.CheckAddr.Registered

private theorem value_reference (c : Context) : value c.p = word c.p.family c.p.port :=
  value_of_mask _ _

private def finalState (s : State) : State := ⟨s.context, call10 s.context.p⟩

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

private theorem put_memory (s : RAMMachine) (dst : Register) (v : RegisterType dst) :
    (put s dst v).mem = s.mem := rfl

private theorem advance_memory (s : RAMMachine) (pc : Address) (dst : Register) (v : RegisterType dst) :
    (advance s pc dst v).mem = s.mem := rfl

private theorem preStore_memory (p : CallState) :
    (put (call7 p) .nextPC (p.pc + 32)).mem = p.entry.mem := by
  simp only [put_memory, call7, call6, call5, call4, call3, call2, call1, advance_memory]

private theorem link_return_memory (s : RAMMachine) (next target : Address) :
    (put (put (put s .nextPC next) .nextPC target) .PC target).mem = s.mem := rfl

private theorem ret_memory (p : CallState) :
    (call10 p).mem = (patchWord (put (call7 p) .nextPC (p.pc + 32)) p.physical (value p)).mem :=
  calc
    (call10 p).mem = (call9 p).mem :=
      link_return_memory (call9 p) (p.pc + 40) p.target
    _ = (call8 p).mem := advance_memory (call8 p) (p.pc + 36) .x10 0
    _ = (patchWord (put (call7 p) .nextPC (p.pc + 32)) p.physical (value p)).mem :=
      put_memory _ .PC (p.pc + 32)

private theorem call10_memory (c : Context) : (call10 c.p).mem =
    (patchWord c.p.entry c.p.physical (word c.p.family c.p.port)).mem := by
  exact (ret_memory c.p).trans
    ((patchWord_memory _ _ (preStore_memory c.p) _ _).trans
      (congrArg (fun w => (patchWord c.p.entry c.p.physical w).mem) (value_reference c)))

private theorem inputWord (s : State) :
    registered.word s = word s.context.p.family s.context.p.port := by
  change word (mappedBytes s.context.mapping s.context.p.input 8)
    (mappedBytes s.context.mapping (s.context.p.input + 8#64) 8) = _
  rw [← s.context.family, ← s.context.port]

private theorem finalMem_eq {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    (finalState s).machine.mem =
      (patchWord s.machine s.context.p.physical (registered.word s)).mem := by
  rw [h.initial, inputWord]
  exact call10_memory s.context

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
  simp [registered, finalState, call10, call9, advance, put, Std.ExtDHashMap.get?_insert]

private theorem finalReturn {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    registered.returned load s (finalState s) := by
  refine ⟨?_, ?_⟩
  · simp [finalState, call10, put, h.link]
  · intro reg pc next status tmp1 tmp2
    change (call10 s.context.p).regs.get? reg = s.machine.regs.get? reg
    rw [h.initial]
    simp [call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put,
      Std.ExtDHashMap.get?_insert, Ne.symm pc, Ne.symm next, Ne.symm status,
      Ne.symm tmp1, Ne.symm tmp2, patchWord_regs]

def fixedTrace (k : Key) : List TraceEvent :=
  [(k.entry, some (k.input, 8), none),
   (k.entry + 4, none, none),
   (k.entry + 8, none, none),
   (k.entry + 12, some (k.input + 8, 8), none),
   (k.entry + 16, none, none),
   (k.entry + 20, none, none),
   (k.entry + 24, none, none),
   (k.entry + 28, none, some (k.output, 8)),
   (k.entry + 32, none, none),
   (k.entry + 36, none, none)]

private theorem trace_fixed {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    observedTrace s = fixedTrace (registered.publicKey load s) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,_⟩ := runPrefixes s.context
  have start : (retireSteps 0).run s.context.p.entry = .ok true s.context.p.entry := rfl
  simp [observedTrace, List.range_succ, observedReg, observedPC, fixedTrace, registered,
    h.initial, ← h.atEntry, start, p1, p2, p3, p4, p5, p6, p7, p8, p9,
    call9, call8, call7, call6, call5, call4, call3, call2, call1,
    advance, put, Std.ExtDHashMap.get?_insert, s.context.pc, s.context.inputReg,
    s.context.outputReg]

private theorem footprint {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    registered.Access load s (observedTrace s) := by
  rw [trace_fixed h]
  refine ⟨rfl, rfl, ?_⟩
  have bound : load.actualEntry.toNat + 40 ≤ 2 ^ 64 := by
    rw [← h.atEntry]
    exact s.context.codeExtent
  have address (n : Nat) (hn : n < 40) :
      (load.actualEntry + BitVec.ofNat 64 n).toNat = load.actualEntry.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have fits (n : Nat) (limit : n + 4 ≤ 40) :
      Fits ⟨load.actualEntry, 40⟩ ⟨.fetch, load.actualEntry + BitVec.ofNat 64 n, 4⟩ := by
    simp only [Fits, address n (by omega)]
    omega
  intro event member
  simp only [registered, fixedTrace, List.map_cons, List.map_nil, List.mem_cons,
    List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem replay {load : Load .linuxRV} {s : State} (h : LoadedEntry load s) :
    (retireSteps 10).run s.machine = .ok true (finalState s).machine := by
  obtain ⟨_,_,_,_,_,_,_,_,_,run⟩ := runPrefixes s.context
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

/-- The fetched trace and the postcondition refer to the same final state. -/
theorem fixedRun {load : Load .linuxRV} {s : State}
    (h : LoadedEntry load s) :
    ∃ t, registered.fetched load s (fixedTrace (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧
      registered.status t = some 0 := by
  exact ⟨finalState s,⟨rfl,replay h,(trace_fixed h).symm⟩,finalMem h,finalReturn h,finalStatus s⟩

theorem linux_equal : LinuxExpected := by
  apply equal_of_execution
  · constructor
    · intro load s h
      exact ⟨observedTrace s, finalState s, rfl, replay h, rfl⟩
    · intro load s events t h fetched
      rw [fetched.2.2, trace_fixed h]
      change 10 ≤ 12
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

end Quic.CheckAddr.RISCV64
