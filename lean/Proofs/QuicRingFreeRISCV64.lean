import Requirements.QuicRingFreeRISCV64Equal
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RingFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode_add (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50613).run s = .ok (.ITYPE (2047, r 10, r 12, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_count (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0a963683).run s = .ok (.LOAD (169, r 12, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_capacity (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x09963703).run s = .ok (.LOAD (153, r 12, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_compare (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e6b6b3).run s = .ok (.RTYPE (r 14, r 13, r 13, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode_store (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe194).run s = .ok (.C_SD (0, cr 3, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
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

private theorem execute_add (s : RAMMachine) (input : Address)
    (known : s.regs.get? .x10 = some input) :
    (execute_ITYPE 2047 (r 10) (r 12) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x12 (input + 2047)) := by
  have read : (rX_bits (r 10)).run s = .ok input s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 input known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem execute_compare (s : RAMMachine) (p : CallState)
    (count : s.regs.get? .x13 = some p.count) (cap : s.regs.get? .x14 = some p.capacity) :
    (execute_RTYPE (r 14) (r 13) (r 13) .SLTU).run s =
      .ok (.Retire_Success ()) (put s .x13 (value p)) := by
  have readCount : (rX_bits (r 13)).run s = .ok p.count s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 p.count count]
  have readCap : (rX_bits (r 14)).run s = .ok p.capacity s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 p.capacity cap]
  simp only [execute_RTYPE, run_bind, readCount, readCap, run_pure]
  by_cases h : p.count.toNat < p.capacity.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, value, h] <;> rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_count (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 12) 169 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 169 (r 12) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_capacity (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 12) 153 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 153 (r 12) (r 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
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


private theorem frame_advance (footprint : Nat → Prop) (s : RAMMachine) (pc : Address)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s pc reg v) := by
  unfold advance
  exact frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_trans (frame_put footprint _ reg v scratch)
      (frame_put footprint _ .PC pc (by simp [ScratchRegister])))

private theorem frame1 (c : Context) : ProtectedFrame c.footprint c.p.entry (call1 c.p) :=
  frame_advance _ _ _ _ _ (by simp [ScratchRegister])

private theorem frame2 (c : Context) : ProtectedFrame c.footprint c.p.entry (call2 c.p) :=
  frame_trans (frame1 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame3 (c : Context) : ProtectedFrame c.footprint c.p.entry (call3 c.p) :=
  frame_trans (frame2 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame4 (c : Context) : ProtectedFrame c.footprint c.p.entry (call4 c.p) :=
  frame_trans (frame3 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (pc : Address) :
    ProtectedFrame c.footprint c.p.entry (put s .nextPC pc) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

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
      else .F_Base (highHalf c.mapping c.p.pc i ++ imageHalf i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem input_word (c : Context) {s : RAMMachine} (offset immediate : Address)
    (off : offset = 0x8a8 ∨ offset = 0x898) (sum : 2047 + immediate = offset)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x12 = some (c.p.input + 2047)) :
    (vmem_read (r 12) immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (c.p.input + offset) 8)) s := by
  have source : (rX_bits (r 12)).run s = .ok (c.p.input + 2047) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 _ pointer]
  have address : c.p.input + 2047 + immediate = c.p.input + offset := by
    rw [BitVec.add_assoc, sum]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have aligned : (c.p.input + offset).toNat % 8 = 0 := by
    rcases off with rfl | rfl <;>
      simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide,
        Nat.add_mod, c.inputAligned]
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2
    (c.loadScope offset off) (c.load offset off)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked offset off)
  rw [← address] at unm ram aligned
  have read := registerWordRead (r 12) source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have pc : c.p.entry.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 0) := by simpa using c.pc
  have fetched : (fetch ()).run c.p.entry = .ok (.F_Base 0x7ff50613) c.p.entry := by
    have high : highHalf c.mapping c.p.pc 0 = 0x7ff5 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 0 (by decide) (frame_refl _ _) pc,
      show imageHalf 0 = 0x0613 by decide +kernel, high]
    rfl
  have input : (put c.p.entry .nextPC (c.p.pc + 4)).regs.get? .x10 = some c.p.input := by
    simp [put, Std.ExtDHashMap.get?_insert, c.inputReg]
  apply retire_base executeSite 0x7ff50613 (.ITYPE (2047, r 10, r 12, .ADDI))
    c.p.pc (c.p.pc + 4) c.pc fetched (decode_add _ (landing_disabled c (frame_refl _ _)))
    (after := put (put c.p.entry .nextPC (c.p.pc + 4)) .x12 (c.p.input + 2047))
  · exact execute_add _ _ input
  · simp [put, Std.ExtDHashMap.get?_insert]

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_Base 0x0a963683) (call1 c.p) := by
    have high : highHalf c.mapping c.p.pc 4 = 0x0a96 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 4 (by decide) (frame1 c) pc,
      show imageHalf 4 = 0x3683 by decide +kernel, high]
    rfl
  let staged := put (call1 c.p) .nextPC (c.p.pc + 4 + 4)
  have pointer : staged.regs.get? .x12 = some (c.p.input + 2047) := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read := input_word c 0x8a8 169 (Or.inl rfl) (by decide)
    (frameStage c (frame1 c) (c.p.pc + 4 + 4)) pointer
  rw [← c.count] at read
  have next : c.p.pc + 4 + 4 = c.p.pc + 8 := by bv_omega
  have step := retire_base executeSite 0x0a963683 (.LOAD (169, r 12, r 13, false, 8))
    (c.p.pc + 4) (c.p.pc + 4 + 4) pc fetched (decode_count _ (landing_disabled c (frame1 c)))
    (after := put staged .x13 c.p.count)
    (execute_count _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call2, advance, next] using step

private theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 8) := by
    simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call2 c.p) = .ok (.F_Base 0x09963703) (call2 c.p) := by
    have high : highHalf c.mapping c.p.pc 8 = 0x0996 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 8 (by decide) (frame2 c) pc,
      show imageHalf 8 = 0x3703 by decide +kernel, high]
    rfl
  let staged := put (call2 c.p) .nextPC (c.p.pc + 8 + 4)
  have pointer : staged.regs.get? .x12 = some (c.p.input + 2047) := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read := input_word c 0x898 153 (Or.inr rfl) (by decide)
    (frameStage c (frame2 c) (c.p.pc + 8 + 4)) pointer
  rw [← c.capacity] at read
  have next : c.p.pc + 8 + 4 = c.p.pc + 12 := by bv_omega
  have step := retire_base executeSite 0x09963703 (.LOAD (153, r 12, r 14, false, 8))
    (c.p.pc + 8) (c.p.pc + 8 + 4) pc fetched (decode_capacity _ (landing_disabled c (frame2 c)))
    (after := put staged .x14 c.p.capacity)
    (execute_capacity _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call3, advance, next] using step

private theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 12) := by
    simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_Base 0x00e6b6b3) (call3 c.p) := by
    have high : highHalf c.mapping c.p.pc 12 = 0x00e6 := by
      unfold highHalf
      rw [if_pos (by decide)]
      decide +kernel
    rw [fetch_at c 12 (by decide) (frame3 c) pc,
      show imageHalf 12 = 0xb6b3 by decide +kernel, high]
    rfl
  let staged := put (call3 c.p) .nextPC (c.p.pc + 12 + 4)
  have count : staged.regs.get? .x13 = some c.p.count := by
    simp [staged, call3, call2, advance, put, Std.ExtDHashMap.get?_insert]
  have cap : staged.regs.get? .x14 = some c.p.capacity := by
    simp [staged, call3, advance, put, Std.ExtDHashMap.get?_insert]
  have next : c.p.pc + 12 + 4 = c.p.pc + 16 := by bv_omega
  have step := retire_base executeSite 0x00e6b6b3 (.RTYPE (r 14, r 13, r 13, .SLTU))
    (c.p.pc + 12) (c.p.pc + 12 + 4) pc fetched (decode_compare _ (landing_disabled c (frame3 c)))
    (after := put staged .x13 (value c.p))
    (execute_compare staged c.p count cap) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, next] using step

private theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 16) := by
    simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call4 c.p) = .ok (.F_RVC 0xe194) (call4 c.p) := by
    rw [fetch_at c 16 (by decide) (frame4 c) pc]
    rfl
  let staged := put (call4 c.p) .nextPC (c.p.pc + 16 + 2)
  have pointer : staged.regs.get? .x11 = some c.p.output := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have data : staged.regs.get? .x13 = some (value c.p) := by
    simp [staged, call4, advance, put, Std.ExtDHashMap.get?_insert]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame4 c) (c.p.pc + 16 + 2)) c.output
  have next : c.p.pc + 16 + 2 = c.p.pc + 18 := by bv_omega
  have step := retire_compressed executeSite 0xe194 (.C_SD (0, cr 3, cr 5))
    (c.p.pc + 16) (c.p.pc + 16 + 2) pc fetched (decode_store _ (zca_of_frame (frame4 c) c.misa))
    (after := patchWord staged c.p.physical (value c.p))
    (store64_mapped staged _ _ _ lease c.outputAligned pointer data)
    (by simp [patchWord, patchRAM, staged, put, Std.ExtDHashMap.get?_insert,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide])
  simpa only [staged, call5, next] using step

private theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 18) := by
    simp [call5, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call5 c.p) = .ok (.F_RVC 0x4501) (call5 c.p) := by
    rw [fetch_at c 18 (by decide) (frame5 c) pc]
    rfl
  let staged := put (call5 c.p) .nextPC (c.p.pc + 18 + 2)
  have next : c.p.pc + 18 + 2 = c.p.pc + 20 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 18) (c.p.pc + 18 + 2) pc fetched (decode_zero _ (zca_of_frame (frame5 c) c.misa))
    (after := put staged .x10 0)
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, next] using step

private theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 20) := by
    simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call6 c.p) = .ok (.F_RVC 0x8082) (call6 c.p) := by
    rw [fetch_at c 20 (by decide) (frame6 c) pc]
    rfl
  let staged := put (call6 c.p) .nextPC (c.p.pc + 20 + 2)
  have frame : ProtectedFrame c.footprint c.p.entry staged :=
    frameStage c (frame6 c) (c.p.pc + 20 + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some (c.p.pc + 20 + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : c.p.pc + 20 + 2 = c.p.pc + 22 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 20) c.p.target pc fetched (decode_return _ (zca_of_frame (frame6 c) c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame c.misa)
      (landing_disabled c frame))
    (by simp [put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, next] using step

theorem retirement_prefixes (c : Context) :
    (retireSteps 1).run c.p.entry = .ok true (call1 c.p) ∧
    (retireSteps 2).run c.p.entry = .ok true (call2 c.p) ∧
    (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
    (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
    (retireSteps 5).run c.p.entry = .ok true (call5 c.p) ∧
    (retireSteps 6).run c.p.entry = .ok true (call6 c.p) ∧
    (retireSteps 7).run c.p.entry = .ok true (call7 c.p) := by
  simp only [retireSteps, run_bind, step1 c, step2 c, step3 c, step4 c,
    step5 c, step6 c, step7 c, run_pure, if_true, and_self]

end Quic.RingFree.RISCV64
