import Proofs.RISCV64ResidentWord
import Requirements.QuicCCLostRISCV64
import Proofs.QuicCCLostReference
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CCLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50793).run s = .ok (.ITYPE (2047, r 10, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x618c).run s = .ok (.C_LD (0, cr 3, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0c97b683).run s = .ok (.LOAD (201, r 15, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02b6f263).run s = .ok (.BTYPE (36, r 11, r 13, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode14 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6210).run s = .ok (.C_LD (0, cr 4, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0cc7b4a3).run s = .ok (.STORE (201, r 12, r 15, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0b97b683).run s = .ok (.LOAD (185, r 15, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode24 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8285).run s = .ok (.C_SRLI (1, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode26 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0cd7b0a3).run s = .ok (.STORE (193, r 13, r 15, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode30 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6705).run s = .ok (.C_LUI (1, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x96070713).run s = .ok (.ITYPE (2400, r 14, r 14, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode36 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e6f363).run s = .ok (.BTYPE (6, r 14, r 13, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode40 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x86ba).run s = .ok (.C_MV (r 13, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode42 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0ad7bca3).run s = .ok (.STORE (185, r 13, r 15, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode46 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode48 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_load4 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 11) false 8).run s =
      .ok (.Retire_Success ()) (put s .x11 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load6 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 15) 201 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 201 (r 15) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load14 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 12) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 12) (r 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_load20 (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 15) 185 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 185 (r 15) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (reg : BitVec 5) (imm : BitVec 12) (data : BitVec 64)
    (read : (rX_bits (r reg)).run s = .ok data s)
    (write : (vmem_write (r 15) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r reg) (r 15) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl


private theorem fetchAt (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ResidentFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  exact fetch_from_mapping _ _ _ pc (c.codeAligned i hi) (zca_of_frame frame.protectedFrame c.misa)
    (initialFetchGranules_to_fetchGranules (c.fetch s frame i hi))

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ResidentFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame.protectedFrame c.misa c.supervisor c.machine c.privilege

private theorem alignedOffset (pointer : Address) (a : Nat) (p : pointer.toNat % 8 = 0)
    (off : a % 8 = 0) : (pointer + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, off]

private theorem readMapped (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : ReadAddress c.p a)
    (aligned : a.toNat % 8 = 0)
    (frame : ResidentFrame c.footprint c.p.entry s)
    (memory : WordUnchanged c.p.entry s (c.physicalRead a))
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, modeRun⟩ := c.mode s frame.1
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have grant := c.load s frame a which memory
  have ram : OrdinaryRead c.map s a 8 (.Load .Data) :=
    ⟨c.physicalRead a, grant.translated, grant.data⟩
  have unm := grant.unmasked
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user modeRun ram aligned
  rwa [address] at read

private theorem writeMapped (c : Context) {s : RAMMachine} (reg : BitVec 5)
    (imm : BitVec 12) (off value : Address)
    (which : off = recoveryOffset ∨ off = windowOffset ∨ off = thresholdOffset)
    (address : c.p.conn + 2047#64 + sign_extend (m := 64) imm = c.p.conn + off)
    (aligned : (c.p.conn + off).toNat % 8 = 0)
    (frame : ResidentFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x15 = some (c.p.conn + 2047))
    (source : (rX_bits (r reg)).run s = .ok value s) :
    (execute_STORE imm (r reg) (r 15) 8).run s =
      .ok (.Retire_Success ()) (patchWord s (c.physical off) value) := by
  have rp : (rX_bits (r 15)).run s = .ok (c.p.conn + 2047) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ pointer]
  have lease := c.store s frame off which
  have unm := lease.unmasked
  have writes := virtualWordWrite lease aligned value
  rw [← address] at unm writes
  have access : (vmem_write (r 15) (sign_extend (m := 64) imm) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s (c.physical off) value) := by
    change (rX_bits (.Regidx 15#5)).run s = .ok (c.p.conn + 2047) s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ _ _ value source access

private theorem addBase (s : RAMMachine) (pointer : Address)
    (known : s.regs.get? .x10 = some pointer) :
    (execute_ITYPE 2047 (r 10) (r 15) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x15 (pointer + 2047)) := by
  have read : (rX_bits (r 10)).run s = .ok pointer s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem subtractFrom4096 (s : RAMMachine) (known : s.regs.get? .x14 = some 4096) :
    (execute_ITYPE 2400 (r 14) (r 14) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x14 2400) := by
  have read : (rX_bits (r 14)).run s = .ok 4096 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

private theorem moveMinimum (s : RAMMachine) (known : s.regs.get? .x14 = some 2400) :
    (execute_RTYPE (r 14) (r 0) (r 13) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x13 2400) := by
  have read : (rX_bits (r 14)).run s = .ok 2400 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ known]
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_RTYPE, run_bind, read, run_pure, zero]
  rfl

private theorem shiftHalf (s : RAMMachine) (window : Address) (known : s.regs.get? .x13 = some window) :
    (execute_SHIFTIOP 1 (r 13) (r 13) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x13 (window >>> 1)) := by
  have read : (rX_bits (r 13)).run s = .ok window s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

private theorem branchGE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (reg : BitVec 5)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits (r 13)).run s = .ok lhs s)
    (right : (rX_bits (r reg)).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r reg) (r 13) .BGEU).run s =
      .ok (.Retire_Success ()) (if rhs.toNat ≤ lhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : rhs.toNat ≤ lhs.toNat <;> simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]


private theorem patchRegs (s : RAMMachine) (ptr value : Address) :
    (patchWord s ptr value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem putMem (s : RAMMachine) (reg : Register) (value : RegisterType reg) :
    (put s reg value).mem = s.mem := rfl

private theorem patchMemCongr {s t : RAMMachine} (ptr value : Address) (same : s.mem = t.mem) :
    (patchWord s ptr value).mem = (patchWord t ptr value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, same]

private theorem relativeDelta (base : Address) (n : Nat) :
    ((relativeAddress base n) - base).toNat = n % 2^64 := by
  rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
  exact BitVec.toNat_ofNat _ _

private theorem relativeAdvance (base : Address) (n m : Nat) :
    relativeAddress base n + BitVec.ofNat 64 m = relativeAddress base (n+m) := by
  simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]

private theorem frameSet (c : Context) {s : RAMMachine}
    (h : ResidentFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ResidentFrame c.footprint c.p.entry (put s reg value) :=
  resident_trans h (resident_put _ _ _ _ scratch)

private theorem frameStore (c : Context) {s : RAMMachine}
    (h : ResidentFrame c.footprint c.p.entry s) (off value : Address)
    (which : off = recoveryOffset ∨ off = windowOffset ∨ off = thresholdOffset) :
    ResidentFrame c.footprint c.p.entry (patchWord s (c.physical off) value) :=
  resident_trans h (resident_patchWord _ _ _ _ (c.physicalSeparate off which))

private theorem replayNoReaction (c : Context)
    (epoch : ¬ newEpoch (before c) (sentWord c)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 16 := by
  let s0 := c.p.entry
  have frame0 : ResidentFrame c.footprint c.p.entry s0 := resident_refl _ _
  let staged0 := put s0 .nextPC ((relativeAddress c.p.base 0) + 4#64)
  let effect0 := put staged0 .x15 ((c.p.conn + 2047))
  let s1 := put effect0 .PC (relativeAddress c.p.base 4)
  have stagedFrame0 : ResidentFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have effectFrame0 : ResidentFrame c.footprint c.p.entry effect0 :=
    frameSet c stagedFrame0 .x15 _ (by simp [ScratchRegister])
  have frame1 : ResidentFrame c.footprint c.p.entry s1 :=
    frameSet c effectFrame0 .PC _ (by simp [ScratchRegister])
  have atPC0 : s0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [s0, relativeAddress] using c.pc
  have fetch0 : (fetch ()).run s0 = .ok (.F_Base 0x7ff50793) s0 := by
    rw [fetchAt c 0 (by decide) frame0 atPC0]
    simp only [highHalf, show 0 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute0 : (executeSite (.ITYPE (2047, r 10, r 15, .ADDI))).run staged0 = .ok (.Retire_Success ()) effect0 := by
    apply addBase
    simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run s0 = .ok true s1 :=
    retire_base executeSite 0x7ff50793 (.ITYPE (2047, r 10, r 15, .ADDI)) (relativeAddress c.p.base 0) (relativeAddress c.p.base 4) atPC0
      fetch0 (decode0 s0 (landingDisabled c frame0)) execute0 next0
  have trace0 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s1 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 0), none, none))
      (by simp only [observeAt, atPC0, bind, Option.bind]; rw [relativeDelta]; simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step0 k
  let staged4 := put s1 .nextPC ((relativeAddress c.p.base 4) + 2#64)
  let effect4 := put staged4 .x11 ((sentWord c))
  let s2 := put effect4 .PC (relativeAddress c.p.base 6)
  have stagedFrame4 : ResidentFrame c.footprint c.p.entry staged4 :=
    frameSet c frame1 .nextPC _ (by simp [ScratchRegister])
  have effectFrame4 : ResidentFrame c.footprint c.p.entry effect4 :=
    frameSet c stagedFrame4 .x11 _ (by simp [ScratchRegister])
  have frame2 : ResidentFrame c.footprint c.p.entry s2 :=
    frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
  have atPC4 : s1.regs.get? .PC = some (relativeAddress c.p.base 4) := by
    exact read_put _ .PC _
  have fetch4 : (fetch ()).run s1 = .ok (.F_RVC 0x618c) s1 := by
    rw [fetchAt c 4 (by decide) frame1 atPC4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read4 : (rX_bits (r 11)).run staged4 = .ok c.p.sentPtr staged4 := by
    have atReg : staged4.regs.get? .x11 = some c.p.sentPtr := by simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x11 _ atReg]
  have execute4 : (executeSite (.C_LD (0, cr 3, cr 3))).run staged4 = .ok (.Retire_Success ()) effect4 := by
    apply execute_load4
    exact readMapped c (r 11) c.p.sentPtr 0 c.p.sentPtr (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inl rfl)
      (c.sentExtent.1) stagedFrame4 (fun _ _ => rfl) read4
  have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 6) := by
    simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step4 : (retireFetched executeSite).run s1 = .ok true s2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 6) atPC4
      fetch4 (decode4 s1 (zca_of_frame frame1.protectedFrame c.misa)) execute4 next4
  have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s2 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 4), some (c.p.sentPtr, 8), none))
      (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step4 k
  let staged6 := put s2 .nextPC ((relativeAddress c.p.base 6) + 4#64)
  let effect6 := put staged6 .x13 ((before c).recovery)
  let s3 := put effect6 .PC (relativeAddress c.p.base 10)
  have stagedFrame6 : ResidentFrame c.footprint c.p.entry staged6 :=
    frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
  have effectFrame6 : ResidentFrame c.footprint c.p.entry effect6 :=
    frameSet c stagedFrame6 .x13 _ (by simp [ScratchRegister])
  have frame3 : ResidentFrame c.footprint c.p.entry s3 :=
    frameSet c effectFrame6 .PC _ (by simp [ScratchRegister])
  have atPC6 : s2.regs.get? .PC = some (relativeAddress c.p.base 6) := by
    exact read_put _ .PC _
  have fetch6 : (fetch ()).run s2 = .ok (.F_Base 0x0c97b683) s2 := by
    rw [fetchAt c 6 (by decide) frame2 atPC6]
    simp only [highHalf, show 6 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read6 : (rX_bits (r 15)).run staged6 = .ok (c.p.conn + 2047) staged6 := by
    have atReg : staged6.regs.get? .x15 = some (c.p.conn + 2047) := by simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged6 .x15 _ atReg]
  have execute6 : (executeSite (.LOAD (201, r 15, r 13, false, 8))).run staged6 = .ok (.Retire_Success ()) effect6 := by
    apply execute_load6
    exact readMapped c (r 15) (c.p.conn + 2047) 201 (c.p.conn + recoveryOffset) (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inr (Or.inl rfl)))
      (alignedOffset c.p.conn 0x8c8 c.stateExtent.1 (by decide)) stagedFrame6 (fun _ _ => rfl) read6
  have next6 : effect6.regs.get? .nextPC = some (relativeAddress c.p.base 10) := by
    simp [effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step6 : (retireFetched executeSite).run s2 = .ok true s3 :=
    retire_base executeSite 0x0c97b683 (.LOAD (201, r 15, r 13, false, 8)) (relativeAddress c.p.base 6) (relativeAddress c.p.base 10) atPC6
      fetch6 (decode6 s2 (landingDisabled c frame2)) execute6 next6
  have trace6 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 6), some ((c.p.conn + recoveryOffset), 8), none))
      (by simp only [observeAt, atPC6, bind, Option.bind]; rw [relativeDelta]; simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step6 k
  let staged10 := put s3 .nextPC ((relativeAddress c.p.base 10) + 4#64)
  let effect10 := put staged10 .nextPC (relativeAddress c.p.base 46)
  let s4 := put effect10 .PC (relativeAddress c.p.base 46)
  have stagedFrame10 : ResidentFrame c.footprint c.p.entry staged10 :=
    frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
  have effectFrame10 : ResidentFrame c.footprint c.p.entry effect10 :=
    frameSet c stagedFrame10 .nextPC _ (by simp [ScratchRegister])
  have frame4 : ResidentFrame c.footprint c.p.entry s4 :=
    frameSet c effectFrame10 .PC _ (by simp [ScratchRegister])
  have atPC10 : s3.regs.get? .PC = some (relativeAddress c.p.base 10) := by
    exact read_put _ .PC _
  have fetch10 : (fetch ()).run s3 = .ok (.F_Base 0x02b6f263) s3 := by
    rw [fetchAt c 10 (by decide) frame3 atPC10]
    simp only [highHalf, show 10 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have left10 : (rX_bits (r 13)).run staged10 = .ok ((before c).recovery) staged10 := by
    have atReg : staged10.regs.get? .x13 = some ((before c).recovery) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x13 _ atReg]
  have right10 : (rX_bits (r 11)).run staged10 = .ok (sentWord c) staged10 := by
    have atReg : staged10.regs.get? .x11 = some (sentWord c) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x11 _ atReg]
  have jump10 : (relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13) = relativeAddress c.p.base 46 := by
    simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
  have align10 : Sail.BitVec.access ((relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13)) 0 = 0#1 := by
    rw [jump10]
    exact c.codeAligned 46 (by decide)
  have condition10 : ((sentWord c).toNat ≤ ((before c).recovery).toNat) := by
    have h : ¬ ((before c).recovery.toNat < (sentWord c).toNat) := epoch
    omega
  have execute10 : (executeSite (.BTYPE (36, r 11, r 13, .BGEU))).run staged10 = .ok (.Retire_Success ()) effect10 := by
    have known : staged10.regs.get? .PC = some (relativeAddress c.p.base 10) := by
      simpa only [staged10, read_put_other _ .nextPC .PC _ (by decide)] using atPC10
    have h := branchGE staged10 (relativeAddress c.p.base 10) 36 11 ((before c).recovery) (sentWord c) known left10 right10
      align10 (zca_of_frame stagedFrame10.protectedFrame c.misa)
    simpa only [executeSite, effect10, if_pos condition10, jump10] using h
  have next10 : effect10.regs.get? .nextPC = some (relativeAddress c.p.base 46) := by
    simp [effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step10 : (retireFetched executeSite).run s3 = .ok true s4 :=
    retire_base executeSite 0x02b6f263 (.BTYPE (36, r 11, r 13, .BGEU)) (relativeAddress c.p.base 10) (relativeAddress c.p.base 46) atPC10
      fetch10 (decode10 s3 (landingDisabled c frame3)) execute10 next10
  have trace10 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 10), none, none))
      (by simp only [observeAt, atPC10, bind, Option.bind]; rw [relativeDelta]; simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step10 k
  let staged46 := put s4 .nextPC ((relativeAddress c.p.base 46) + 2#64)
  let effect46 := put staged46 .x10 (0)
  let s5 := put effect46 .PC (relativeAddress c.p.base 48)
  have stagedFrame46 : ResidentFrame c.footprint c.p.entry staged46 :=
    frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
  have effectFrame46 : ResidentFrame c.footprint c.p.entry effect46 :=
    frameSet c stagedFrame46 .x10 _ (by simp [ScratchRegister])
  have frame5 : ResidentFrame c.footprint c.p.entry s5 :=
    frameSet c effectFrame46 .PC _ (by simp [ScratchRegister])
  have atPC46 : s4.regs.get? .PC = some (relativeAddress c.p.base 46) := by
    exact read_put _ .PC _
  have fetch46 : (fetch ()).run s4 = .ok (.F_RVC 0x4501) s4 := by
    rw [fetchAt c 46 (by decide) frame4 atPC46]
    simp only [highHalf, show 46 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute46 : (executeSite (.C_LI (0, r 10))).run staged46 = .ok (.Retire_Success ()) effect46 := by
    rfl
  have next46 : effect46.regs.get? .nextPC = some (relativeAddress c.p.base 48) := by
    simp [effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step46 : (retireFetched executeSite).run s4 = .ok true s5 :=
    retire_compressed executeSite 0x4501 (.C_LI (0, r 10)) (relativeAddress c.p.base 46) (relativeAddress c.p.base 48) atPC46
      fetch46 (decode46 s4 (zca_of_frame frame4.protectedFrame c.misa)) execute46 next46
  have trace46 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 46), none, none))
      (by simp only [observeAt, atPC46, bind, Option.bind]; rw [relativeDelta]; simp [staged46, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step46 k
  let staged48 := put s5 .nextPC ((relativeAddress c.p.base 48) + 2#64)
  let effect48 := put staged48 .nextPC c.p.target
  let s6 := put effect48 .PC c.p.target
  have stagedFrame48 : ResidentFrame c.footprint c.p.entry staged48 :=
    frameSet c frame5 .nextPC _ (by simp [ScratchRegister])
  have effectFrame48 : ResidentFrame c.footprint c.p.entry effect48 :=
    frameSet c stagedFrame48 .nextPC _ (by simp [ScratchRegister])
  have frame6 : ResidentFrame c.footprint c.p.entry s6 :=
    frameSet c effectFrame48 .PC _ (by simp [ScratchRegister])
  have atPC48 : s5.regs.get? .PC = some (relativeAddress c.p.base 48) := by
    exact read_put _ .PC _
  have fetch48 : (fetch ()).run s5 = .ok (.F_RVC 0x8082) s5 := by
    rw [fetchAt c 48 (by decide) frame5 atPC48]
    rfl
  have execute48 : (executeSite (.C_JR (r 1))).run staged48 = .ok (.Retire_Success ()) effect48 := by
    apply run_link_return staged48 _ _ (by simp [staged48, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame stagedFrame48.protectedFrame c.misa) (landingDisabled c stagedFrame48)
  have next48 : effect48.regs.get? .nextPC = some c.p.target := by
    simp [effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step48 : (retireFetched executeSite).run s5 = .ok true s6 :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 48) c.p.target atPC48
      fetch48 (decode48 s5 (zca_of_frame frame5.protectedFrame c.misa)) execute48 next48
  have trace48 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s6 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 48), none, none))
      (by simp only [observeAt, atPC48, bind, Option.bind]; rw [relativeDelta]; simp [staged48, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step48 k
  refine ⟨s6, ?_, ?_, ?_, ?_⟩
  · simpa only [expectedTrace, epoch, if_neg, List.cons_append, List.nil_append] using
      trace0 (trace4 (trace6 (trace10 (trace46 (trace48 (Fetched.done s6))))))
  · simp [referenceMemory, epoch, s0, s1, s2, s3, s4, s5, s6, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect46, staged46, effect48, staged48, putMem]
  · refine ⟨read_put _ .PC _, ?_, ?_⟩
    · simp [s0, s1, s2, s3, s4, s5, s6, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect46, staged46, effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, status]
    · intro reg hp hn ha hb hc hd he hf
      simp only [s0, s1, s2, s3, s4, s5, s6, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect46, staged46, effect48, staged48, patchRegs, read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ ha, read_put_other _ .x11 reg _ hb, read_put_other _ .x12 reg _ hc,
        read_put_other _ .x13 reg _ hd, read_put_other _ .x14 reg _ he, read_put_other _ .x15 reg _ hf]
  · simp [expectedTrace, epoch]

private theorem replayAboveFloor (c : Context)
    (epoch : newEpoch (before c) (sentWord c))
    (small : ¬ ((before c).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 16 := by
  let half := (before c).window >>> 1
  have halfNat : half.toNat = (before c).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have compareFloor : ¬ (half.toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  have compareFloorNat : ¬ (((before c).window >>> 1).toNat < 2400) := compareFloor
  let s0 := c.p.entry
  have frame0 : ResidentFrame c.footprint c.p.entry s0 := resident_refl _ _
  let staged0 := put s0 .nextPC ((relativeAddress c.p.base 0) + 4#64)
  let effect0 := put staged0 .x15 ((c.p.conn + 2047))
  let s1 := put effect0 .PC (relativeAddress c.p.base 4)
  have stagedFrame0 : ResidentFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have effectFrame0 : ResidentFrame c.footprint c.p.entry effect0 :=
    frameSet c stagedFrame0 .x15 _ (by simp [ScratchRegister])
  have frame1 : ResidentFrame c.footprint c.p.entry s1 :=
    frameSet c effectFrame0 .PC _ (by simp [ScratchRegister])
  have atPC0 : s0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [s0, relativeAddress] using c.pc
  have fetch0 : (fetch ()).run s0 = .ok (.F_Base 0x7ff50793) s0 := by
    rw [fetchAt c 0 (by decide) frame0 atPC0]
    simp only [highHalf, show 0 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute0 : (executeSite (.ITYPE (2047, r 10, r 15, .ADDI))).run staged0 = .ok (.Retire_Success ()) effect0 := by
    apply addBase
    simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run s0 = .ok true s1 :=
    retire_base executeSite 0x7ff50793 (.ITYPE (2047, r 10, r 15, .ADDI)) (relativeAddress c.p.base 0) (relativeAddress c.p.base 4) atPC0
      fetch0 (decode0 s0 (landingDisabled c frame0)) execute0 next0
  have trace0 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s1 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 0), none, none))
      (by simp only [observeAt, atPC0, bind, Option.bind]; rw [relativeDelta]; simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step0 k
  let staged4 := put s1 .nextPC ((relativeAddress c.p.base 4) + 2#64)
  let effect4 := put staged4 .x11 ((sentWord c))
  let s2 := put effect4 .PC (relativeAddress c.p.base 6)
  have stagedFrame4 : ResidentFrame c.footprint c.p.entry staged4 :=
    frameSet c frame1 .nextPC _ (by simp [ScratchRegister])
  have effectFrame4 : ResidentFrame c.footprint c.p.entry effect4 :=
    frameSet c stagedFrame4 .x11 _ (by simp [ScratchRegister])
  have frame2 : ResidentFrame c.footprint c.p.entry s2 :=
    frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
  have atPC4 : s1.regs.get? .PC = some (relativeAddress c.p.base 4) := by
    exact read_put _ .PC _
  have fetch4 : (fetch ()).run s1 = .ok (.F_RVC 0x618c) s1 := by
    rw [fetchAt c 4 (by decide) frame1 atPC4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read4 : (rX_bits (r 11)).run staged4 = .ok c.p.sentPtr staged4 := by
    have atReg : staged4.regs.get? .x11 = some c.p.sentPtr := by simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x11 _ atReg]
  have execute4 : (executeSite (.C_LD (0, cr 3, cr 3))).run staged4 = .ok (.Retire_Success ()) effect4 := by
    apply execute_load4
    exact readMapped c (r 11) c.p.sentPtr 0 c.p.sentPtr (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inl rfl)
      (c.sentExtent.1) stagedFrame4 (fun _ _ => rfl) read4
  have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 6) := by
    simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step4 : (retireFetched executeSite).run s1 = .ok true s2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 6) atPC4
      fetch4 (decode4 s1 (zca_of_frame frame1.protectedFrame c.misa)) execute4 next4
  have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s2 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 4), some (c.p.sentPtr, 8), none))
      (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step4 k
  let staged6 := put s2 .nextPC ((relativeAddress c.p.base 6) + 4#64)
  let effect6 := put staged6 .x13 ((before c).recovery)
  let s3 := put effect6 .PC (relativeAddress c.p.base 10)
  have stagedFrame6 : ResidentFrame c.footprint c.p.entry staged6 :=
    frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
  have effectFrame6 : ResidentFrame c.footprint c.p.entry effect6 :=
    frameSet c stagedFrame6 .x13 _ (by simp [ScratchRegister])
  have frame3 : ResidentFrame c.footprint c.p.entry s3 :=
    frameSet c effectFrame6 .PC _ (by simp [ScratchRegister])
  have atPC6 : s2.regs.get? .PC = some (relativeAddress c.p.base 6) := by
    exact read_put _ .PC _
  have fetch6 : (fetch ()).run s2 = .ok (.F_Base 0x0c97b683) s2 := by
    rw [fetchAt c 6 (by decide) frame2 atPC6]
    simp only [highHalf, show 6 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read6 : (rX_bits (r 15)).run staged6 = .ok (c.p.conn + 2047) staged6 := by
    have atReg : staged6.regs.get? .x15 = some (c.p.conn + 2047) := by simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged6 .x15 _ atReg]
  have execute6 : (executeSite (.LOAD (201, r 15, r 13, false, 8))).run staged6 = .ok (.Retire_Success ()) effect6 := by
    apply execute_load6
    exact readMapped c (r 15) (c.p.conn + 2047) 201 (c.p.conn + recoveryOffset) (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inr (Or.inl rfl)))
      (alignedOffset c.p.conn 0x8c8 c.stateExtent.1 (by decide)) stagedFrame6 (fun _ _ => rfl) read6
  have next6 : effect6.regs.get? .nextPC = some (relativeAddress c.p.base 10) := by
    simp [effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step6 : (retireFetched executeSite).run s2 = .ok true s3 :=
    retire_base executeSite 0x0c97b683 (.LOAD (201, r 15, r 13, false, 8)) (relativeAddress c.p.base 6) (relativeAddress c.p.base 10) atPC6
      fetch6 (decode6 s2 (landingDisabled c frame2)) execute6 next6
  have trace6 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 6), some ((c.p.conn + recoveryOffset), 8), none))
      (by simp only [observeAt, atPC6, bind, Option.bind]; rw [relativeDelta]; simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step6 k
  let staged10 := put s3 .nextPC ((relativeAddress c.p.base 10) + 4#64)
  let effect10 := staged10
  let s4 := put effect10 .PC (relativeAddress c.p.base 14)
  have stagedFrame10 : ResidentFrame c.footprint c.p.entry staged10 :=
    frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
  have effectFrame10 : ResidentFrame c.footprint c.p.entry effect10 :=
    stagedFrame10
  have frame4 : ResidentFrame c.footprint c.p.entry s4 :=
    frameSet c effectFrame10 .PC _ (by simp [ScratchRegister])
  have atPC10 : s3.regs.get? .PC = some (relativeAddress c.p.base 10) := by
    exact read_put _ .PC _
  have fetch10 : (fetch ()).run s3 = .ok (.F_Base 0x02b6f263) s3 := by
    rw [fetchAt c 10 (by decide) frame3 atPC10]
    simp only [highHalf, show 10 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have left10 : (rX_bits (r 13)).run staged10 = .ok ((before c).recovery) staged10 := by
    have atReg : staged10.regs.get? .x13 = some ((before c).recovery) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x13 _ atReg]
  have right10 : (rX_bits (r 11)).run staged10 = .ok (sentWord c) staged10 := by
    have atReg : staged10.regs.get? .x11 = some (sentWord c) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x11 _ atReg]
  have jump10 : (relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13) = relativeAddress c.p.base 46 := by
    simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
  have align10 : Sail.BitVec.access ((relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13)) 0 = 0#1 := by
    rw [jump10]
    exact c.codeAligned 46 (by decide)
  have condition10 : ¬ ((sentWord c).toNat ≤ ((before c).recovery).toNat) := by
    have h : ((before c).recovery.toNat < (sentWord c).toNat) := epoch
    omega
  have execute10 : (executeSite (.BTYPE (36, r 11, r 13, .BGEU))).run staged10 = .ok (.Retire_Success ()) effect10 := by
    have known : staged10.regs.get? .PC = some (relativeAddress c.p.base 10) := by
      simpa only [staged10, read_put_other _ .nextPC .PC _ (by decide)] using atPC10
    have h := branchGE staged10 (relativeAddress c.p.base 10) 36 11 ((before c).recovery) (sentWord c) known left10 right10
      align10 (zca_of_frame stagedFrame10.protectedFrame c.misa)
    simpa only [executeSite, effect10, if_neg condition10, jump10] using h
  have next10 : effect10.regs.get? .nextPC = some (relativeAddress c.p.base 14) := by
    simp [effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step10 : (retireFetched executeSite).run s3 = .ok true s4 :=
    retire_base executeSite 0x02b6f263 (.BTYPE (36, r 11, r 13, .BGEU)) (relativeAddress c.p.base 10) (relativeAddress c.p.base 14) atPC10
      fetch10 (decode10 s3 (landingDisabled c frame3)) execute10 next10
  have trace10 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 10), none, none))
      (by simp only [observeAt, atPC10, bind, Option.bind]; rw [relativeDelta]; simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step10 k
  let staged14 := put s4 .nextPC ((relativeAddress c.p.base 14) + 2#64)
  let effect14 := put staged14 .x12 ((nowWord c))
  let s5 := put effect14 .PC (relativeAddress c.p.base 16)
  have stagedFrame14 : ResidentFrame c.footprint c.p.entry staged14 :=
    frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
  have effectFrame14 : ResidentFrame c.footprint c.p.entry effect14 :=
    frameSet c stagedFrame14 .x12 _ (by simp [ScratchRegister])
  have frame5 : ResidentFrame c.footprint c.p.entry s5 :=
    frameSet c effectFrame14 .PC _ (by simp [ScratchRegister])
  have atPC14 : s4.regs.get? .PC = some (relativeAddress c.p.base 14) := by
    exact read_put _ .PC _
  have fetch14 : (fetch ()).run s4 = .ok (.F_RVC 0x6210) s4 := by
    rw [fetchAt c 14 (by decide) frame4 atPC14]
    simp only [highHalf, show 14 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read14 : (rX_bits (r 12)).run staged14 = .ok c.p.nowPtr staged14 := by
    have atReg : staged14.regs.get? .x12 = some c.p.nowPtr := by simp [staged14, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged14 .x12 _ atReg]
  have execute14 : (executeSite (.C_LD (0, cr 4, cr 4))).run staged14 = .ok (.Retire_Success ()) effect14 := by
    apply execute_load14
    exact readMapped c (r 12) c.p.nowPtr 0 c.p.nowPtr (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inl rfl))
      (c.nowExtent.1) stagedFrame14 (fun _ _ => rfl) read14
  have next14 : effect14.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
    simp [effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step14 : (retireFetched executeSite).run s4 = .ok true s5 :=
    retire_compressed executeSite 0x6210 (.C_LD (0, cr 4, cr 4)) (relativeAddress c.p.base 14) (relativeAddress c.p.base 16) atPC14
      fetch14 (decode14 s4 (zca_of_frame frame4.protectedFrame c.misa)) execute14 next14
  have trace14 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 14), some (c.p.nowPtr, 8), none))
      (by simp only [observeAt, atPC14, bind, Option.bind]; rw [relativeDelta]; simp [staged14, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step14 k
  let staged16 := put s5 .nextPC ((relativeAddress c.p.base 16) + 4#64)
  let effect16 := patchWord staged16 (c.physical recoveryOffset) ((nowWord c))
  let s6 := put effect16 .PC (relativeAddress c.p.base 20)
  have stagedFrame16 : ResidentFrame c.footprint c.p.entry staged16 :=
    frameSet c frame5 .nextPC _ (by simp [ScratchRegister])
  have effectFrame16 : ResidentFrame c.footprint c.p.entry effect16 :=
    frameStore c stagedFrame16 recoveryOffset _ (Or.inl rfl)
  have frame6 : ResidentFrame c.footprint c.p.entry s6 :=
    frameSet c effectFrame16 .PC _ (by simp [ScratchRegister])
  have atPC16 : s5.regs.get? .PC = some (relativeAddress c.p.base 16) := by
    exact read_put _ .PC _
  have fetch16 : (fetch ()).run s5 = .ok (.F_Base 0x0cc7b4a3) s5 := by
    rw [fetchAt c 16 (by decide) frame5 atPC16]
    simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue16 : (rX_bits (r 12)).run staged16 = .ok ((nowWord c)) staged16 := by
    have atReg : staged16.regs.get? .x12 = some ((nowWord c)) := by simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged16 .x12 _ atReg]
  have execute16 : (executeSite (.STORE (201, r 12, r 15, 8))).run staged16 = .ok (.Retire_Success ()) effect16 := by
    apply writeMapped c 12 201 recoveryOffset ((nowWord c)) (Or.inl rfl)
    · simp [BitVec.add_assoc, recoveryOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8c8 c.stateExtent.1 (by decide)
    · exact stagedFrame16
    · simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue16
  have next16 : effect16.regs.get? .nextPC = some (relativeAddress c.p.base 20) := by
    simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeSite).run s5 = .ok true s6 :=
    retire_base executeSite 0x0cc7b4a3 (.STORE (201, r 12, r 15, 8)) (relativeAddress c.p.base 16) (relativeAddress c.p.base 20) atPC16
      fetch16 (decode16 s5 (landingDisabled c frame5)) execute16 next16
  have trace16 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s6 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 16), none, some ((c.p.conn + recoveryOffset), 8)))
      (by simp only [observeAt, atPC16, bind, Option.bind]; rw [relativeDelta]; simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step16 k
  let staged20 := put s6 .nextPC ((relativeAddress c.p.base 20) + 4#64)
  let effect20 := put staged20 .x13 ((before c).window)
  let s7 := put effect20 .PC (relativeAddress c.p.base 24)
  have stagedFrame20 : ResidentFrame c.footprint c.p.entry staged20 :=
    frameSet c frame6 .nextPC _ (by simp [ScratchRegister])
  have effectFrame20 : ResidentFrame c.footprint c.p.entry effect20 :=
    frameSet c stagedFrame20 .x13 _ (by simp [ScratchRegister])
  have frame7 : ResidentFrame c.footprint c.p.entry s7 :=
    frameSet c effectFrame20 .PC _ (by simp [ScratchRegister])
  have atPC20 : s6.regs.get? .PC = some (relativeAddress c.p.base 20) := by
    exact read_put _ .PC _
  have fetch20 : (fetch ()).run s6 = .ok (.F_Base 0x0b97b683) s6 := by
    rw [fetchAt c 20 (by decide) frame6 atPC20]
    simp only [highHalf, show 20 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read20 : (rX_bits (r 15)).run staged20 = .ok (c.p.conn + 2047) staged20 := by
    have atReg : staged20.regs.get? .x15 = some (c.p.conn + 2047) := by simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged20 .x15 _ atReg]
  have unchangedWindow20 : WordUnchanged c.p.entry staged20 (c.physicalRead (c.p.conn + windowOffset)) := by
    rw [c.windowBacking]
    intro i hi
    simp only [staged20, s6, effect16, staged16, putMem]
    rw [patchWord_outside]
    · rfl
    · intro j hj equals
      exact c.distinctWords windowOffset recoveryOffset (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (by decide) i hi j hj (BitVec.eq_of_toNat_eq equals)
  have execute20 : (executeSite (.LOAD (185, r 15, r 13, false, 8))).run staged20 = .ok (.Retire_Success ()) effect20 := by
    apply execute_load20
    exact readMapped c (r 15) (c.p.conn + 2047) 185 (c.p.conn + windowOffset) (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inr (Or.inr rfl)))
      (alignedOffset c.p.conn 0x8b8 c.stateExtent.1 (by decide)) stagedFrame20 unchangedWindow20 read20
  have next20 : effect20.regs.get? .nextPC = some (relativeAddress c.p.base 24) := by
    simp [effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step20 : (retireFetched executeSite).run s6 = .ok true s7 :=
    retire_base executeSite 0x0b97b683 (.LOAD (185, r 15, r 13, false, 8)) (relativeAddress c.p.base 20) (relativeAddress c.p.base 24) atPC20
      fetch20 (decode20 s6 (landingDisabled c frame6)) execute20 next20
  have trace20 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s7 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 20), some ((c.p.conn + windowOffset), 8), none))
      (by simp only [observeAt, atPC20, bind, Option.bind]; rw [relativeDelta]; simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step20 k
  let staged24 := put s7 .nextPC ((relativeAddress c.p.base 24) + 2#64)
  let effect24 := put staged24 .x13 (half)
  let s8 := put effect24 .PC (relativeAddress c.p.base 26)
  have stagedFrame24 : ResidentFrame c.footprint c.p.entry staged24 :=
    frameSet c frame7 .nextPC _ (by simp [ScratchRegister])
  have effectFrame24 : ResidentFrame c.footprint c.p.entry effect24 :=
    frameSet c stagedFrame24 .x13 _ (by simp [ScratchRegister])
  have frame8 : ResidentFrame c.footprint c.p.entry s8 :=
    frameSet c effectFrame24 .PC _ (by simp [ScratchRegister])
  have atPC24 : s7.regs.get? .PC = some (relativeAddress c.p.base 24) := by
    exact read_put _ .PC _
  have fetch24 : (fetch ()).run s7 = .ok (.F_RVC 0x8285) s7 := by
    rw [fetchAt c 24 (by decide) frame7 atPC24]
    simp only [highHalf, show 24 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute24 : (executeSite (.C_SRLI (1, cr 5))).run staged24 = .ok (.Retire_Success ()) effect24 := by
    apply shiftHalf
    simp [staged24, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next24 : effect24.regs.get? .nextPC = some (relativeAddress c.p.base 26) := by
    simp [effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step24 : (retireFetched executeSite).run s7 = .ok true s8 :=
    retire_compressed executeSite 0x8285 (.C_SRLI (1, cr 5)) (relativeAddress c.p.base 24) (relativeAddress c.p.base 26) atPC24
      fetch24 (decode24 s7 (zca_of_frame frame7.protectedFrame c.misa)) execute24 next24
  have trace24 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s8 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 24), none, none))
      (by simp only [observeAt, atPC24, bind, Option.bind]; rw [relativeDelta]; simp [staged24, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step24 k
  let staged26 := put s8 .nextPC ((relativeAddress c.p.base 26) + 4#64)
  let effect26 := patchWord staged26 (c.physical thresholdOffset) (half)
  let s9 := put effect26 .PC (relativeAddress c.p.base 30)
  have stagedFrame26 : ResidentFrame c.footprint c.p.entry staged26 :=
    frameSet c frame8 .nextPC _ (by simp [ScratchRegister])
  have effectFrame26 : ResidentFrame c.footprint c.p.entry effect26 :=
    frameStore c stagedFrame26 thresholdOffset _ (Or.inr (Or.inr rfl))
  have frame9 : ResidentFrame c.footprint c.p.entry s9 :=
    frameSet c effectFrame26 .PC _ (by simp [ScratchRegister])
  have atPC26 : s8.regs.get? .PC = some (relativeAddress c.p.base 26) := by
    exact read_put _ .PC _
  have fetch26 : (fetch ()).run s8 = .ok (.F_Base 0x0cd7b0a3) s8 := by
    rw [fetchAt c 26 (by decide) frame8 atPC26]
    simp only [highHalf, show 26 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue26 : (rX_bits (r 13)).run staged26 = .ok (half) staged26 := by
    have atReg : staged26.regs.get? .x13 = some (half) := by simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged26 .x13 _ atReg]
  have execute26 : (executeSite (.STORE (193, r 13, r 15, 8))).run staged26 = .ok (.Retire_Success ()) effect26 := by
    apply writeMapped c 13 193 thresholdOffset (half) (Or.inr (Or.inr rfl))
    · simp [BitVec.add_assoc, thresholdOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8c0 c.stateExtent.1 (by decide)
    · exact stagedFrame26
    · simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue26
  have next26 : effect26.regs.get? .nextPC = some (relativeAddress c.p.base 30) := by
    simp [effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step26 : (retireFetched executeSite).run s8 = .ok true s9 :=
    retire_base executeSite 0x0cd7b0a3 (.STORE (193, r 13, r 15, 8)) (relativeAddress c.p.base 26) (relativeAddress c.p.base 30) atPC26
      fetch26 (decode26 s8 (landingDisabled c frame8)) execute26 next26
  have trace26 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s9 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 26), none, some ((c.p.conn + thresholdOffset), 8)))
      (by simp only [observeAt, atPC26, bind, Option.bind]; rw [relativeDelta]; simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step26 k
  let staged30 := put s9 .nextPC ((relativeAddress c.p.base 30) + 2#64)
  let effect30 := put staged30 .x14 (4096)
  let s10 := put effect30 .PC (relativeAddress c.p.base 32)
  have stagedFrame30 : ResidentFrame c.footprint c.p.entry staged30 :=
    frameSet c frame9 .nextPC _ (by simp [ScratchRegister])
  have effectFrame30 : ResidentFrame c.footprint c.p.entry effect30 :=
    frameSet c stagedFrame30 .x14 _ (by simp [ScratchRegister])
  have frame10 : ResidentFrame c.footprint c.p.entry s10 :=
    frameSet c effectFrame30 .PC _ (by simp [ScratchRegister])
  have atPC30 : s9.regs.get? .PC = some (relativeAddress c.p.base 30) := by
    exact read_put _ .PC _
  have fetch30 : (fetch ()).run s9 = .ok (.F_RVC 0x6705) s9 := by
    rw [fetchAt c 30 (by decide) frame9 atPC30]
    simp only [highHalf, show 30 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute30 : (executeSite (.C_LUI (1, r 14))).run staged30 = .ok (.Retire_Success ()) effect30 := by
    rfl
  have next30 : effect30.regs.get? .nextPC = some (relativeAddress c.p.base 32) := by
    simp [effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step30 : (retireFetched executeSite).run s9 = .ok true s10 :=
    retire_compressed executeSite 0x6705 (.C_LUI (1, r 14)) (relativeAddress c.p.base 30) (relativeAddress c.p.base 32) atPC30
      fetch30 (decode30 s9 (zca_of_frame frame9.protectedFrame c.misa)) execute30 next30
  have trace30 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s10 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 30), none, none))
      (by simp only [observeAt, atPC30, bind, Option.bind]; rw [relativeDelta]; simp [staged30, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step30 k
  let staged32 := put s10 .nextPC ((relativeAddress c.p.base 32) + 4#64)
  let effect32 := put staged32 .x14 (2400)
  let s11 := put effect32 .PC (relativeAddress c.p.base 36)
  have stagedFrame32 : ResidentFrame c.footprint c.p.entry staged32 :=
    frameSet c frame10 .nextPC _ (by simp [ScratchRegister])
  have effectFrame32 : ResidentFrame c.footprint c.p.entry effect32 :=
    frameSet c stagedFrame32 .x14 _ (by simp [ScratchRegister])
  have frame11 : ResidentFrame c.footprint c.p.entry s11 :=
    frameSet c effectFrame32 .PC _ (by simp [ScratchRegister])
  have atPC32 : s10.regs.get? .PC = some (relativeAddress c.p.base 32) := by
    exact read_put _ .PC _
  have fetch32 : (fetch ()).run s10 = .ok (.F_Base 0x96070713) s10 := by
    rw [fetchAt c 32 (by decide) frame10 atPC32]
    simp only [highHalf, show 32 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute32 : (executeSite (.ITYPE (2400, r 14, r 14, .ADDI))).run staged32 = .ok (.Retire_Success ()) effect32 := by
    apply subtractFrom4096
    simp [staged32, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next32 : effect32.regs.get? .nextPC = some (relativeAddress c.p.base 36) := by
    simp [effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step32 : (retireFetched executeSite).run s10 = .ok true s11 :=
    retire_base executeSite 0x96070713 (.ITYPE (2400, r 14, r 14, .ADDI)) (relativeAddress c.p.base 32) (relativeAddress c.p.base 36) atPC32
      fetch32 (decode32 s10 (landingDisabled c frame10)) execute32 next32
  have trace32 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s11 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 32), none, none))
      (by simp only [observeAt, atPC32, bind, Option.bind]; rw [relativeDelta]; simp [staged32, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step32 k
  let staged36 := put s11 .nextPC ((relativeAddress c.p.base 36) + 4#64)
  let effect36 := put staged36 .nextPC (relativeAddress c.p.base 42)
  let s12 := put effect36 .PC (relativeAddress c.p.base 42)
  have stagedFrame36 : ResidentFrame c.footprint c.p.entry staged36 :=
    frameSet c frame11 .nextPC _ (by simp [ScratchRegister])
  have effectFrame36 : ResidentFrame c.footprint c.p.entry effect36 :=
    frameSet c stagedFrame36 .nextPC _ (by simp [ScratchRegister])
  have frame12 : ResidentFrame c.footprint c.p.entry s12 :=
    frameSet c effectFrame36 .PC _ (by simp [ScratchRegister])
  have atPC36 : s11.regs.get? .PC = some (relativeAddress c.p.base 36) := by
    exact read_put _ .PC _
  have fetch36 : (fetch ()).run s11 = .ok (.F_Base 0x00e6f363) s11 := by
    rw [fetchAt c 36 (by decide) frame11 atPC36]
    simp only [highHalf, show 36 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have left36 : (rX_bits (r 13)).run staged36 = .ok (half) staged36 := by
    have atReg : staged36.regs.get? .x13 = some (half) := by simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged36 .x13 _ atReg]
  have right36 : (rX_bits (r 14)).run staged36 = .ok (2400) staged36 := by
    have atReg : staged36.regs.get? .x14 = some (2400) := by simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged36 .x14 _ atReg]
  have jump36 : (relativeAddress c.p.base 36) + sign_extend (m := 64) (6 : BitVec 13) = relativeAddress c.p.base 42 := by
    simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
  have align36 : Sail.BitVec.access ((relativeAddress c.p.base 36) + sign_extend (m := 64) (6 : BitVec 13)) 0 = 0#1 := by
    rw [jump36]
    exact c.codeAligned 42 (by decide)
  have condition36 : ((2400#64).toNat ≤ (half).toNat) := by
    change (2400 ≤ half.toNat)
    omega
  have execute36 : (executeSite (.BTYPE (6, r 14, r 13, .BGEU))).run staged36 = .ok (.Retire_Success ()) effect36 := by
    have known : staged36.regs.get? .PC = some (relativeAddress c.p.base 36) := by
      simpa only [staged36, read_put_other _ .nextPC .PC _ (by decide)] using atPC36
    have h := branchGE staged36 (relativeAddress c.p.base 36) 6 14 (half) (2400) known left36 right36
      align36 (zca_of_frame stagedFrame36.protectedFrame c.misa)
    unfold executeSite
    rw [h]
    split
    · rw [jump36]
    · rename_i contrary
      exact False.elim (contrary condition36)
  have next36 : effect36.regs.get? .nextPC = some (relativeAddress c.p.base 42) := by
    simp [effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step36 : (retireFetched executeSite).run s11 = .ok true s12 :=
    retire_base executeSite 0x00e6f363 (.BTYPE (6, r 14, r 13, .BGEU)) (relativeAddress c.p.base 36) (relativeAddress c.p.base 42) atPC36
      fetch36 (decode36 s11 (landingDisabled c frame11)) execute36 next36
  have trace36 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s12 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 36), none, none))
      (by simp only [observeAt, atPC36, bind, Option.bind]; rw [relativeDelta]; simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step36 k
  let staged42 := put s12 .nextPC ((relativeAddress c.p.base 42) + 4#64)
  let effect42 := patchWord staged42 (c.physical windowOffset) (half)
  let s13 := put effect42 .PC (relativeAddress c.p.base 46)
  have stagedFrame42 : ResidentFrame c.footprint c.p.entry staged42 :=
    frameSet c frame12 .nextPC _ (by simp [ScratchRegister])
  have effectFrame42 : ResidentFrame c.footprint c.p.entry effect42 :=
    frameStore c stagedFrame42 windowOffset _ (Or.inr (Or.inl rfl))
  have frame13 : ResidentFrame c.footprint c.p.entry s13 :=
    frameSet c effectFrame42 .PC _ (by simp [ScratchRegister])
  have atPC42 : s12.regs.get? .PC = some (relativeAddress c.p.base 42) := by
    exact read_put _ .PC _
  have fetch42 : (fetch ()).run s12 = .ok (.F_Base 0x0ad7bca3) s12 := by
    rw [fetchAt c 42 (by decide) frame12 atPC42]
    simp only [highHalf, show 42 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue42 : (rX_bits (r 13)).run staged42 = .ok (half) staged42 := by
    have atReg : staged42.regs.get? .x13 = some (half) := by simp [staged42, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged42 .x13 _ atReg]
  have execute42 : (executeSite (.STORE (185, r 13, r 15, 8))).run staged42 = .ok (.Retire_Success ()) effect42 := by
    apply writeMapped c 13 185 windowOffset (half) (Or.inr (Or.inl rfl))
    · simp [BitVec.add_assoc, windowOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8b8 c.stateExtent.1 (by decide)
    · exact stagedFrame42
    · simp [staged42, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue42
  have next42 : effect42.regs.get? .nextPC = some (relativeAddress c.p.base 46) := by
    simp [effect42, staged42, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step42 : (retireFetched executeSite).run s12 = .ok true s13 :=
    retire_base executeSite 0x0ad7bca3 (.STORE (185, r 13, r 15, 8)) (relativeAddress c.p.base 42) (relativeAddress c.p.base 46) atPC42
      fetch42 (decode42 s12 (landingDisabled c frame12)) execute42 next42
  have trace42 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s13 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 42), none, some ((c.p.conn + windowOffset), 8)))
      (by simp only [observeAt, atPC42, bind, Option.bind]; rw [relativeDelta]; simp [staged42, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step42 k
  let staged46 := put s13 .nextPC ((relativeAddress c.p.base 46) + 2#64)
  let effect46 := put staged46 .x10 (0)
  let s14 := put effect46 .PC (relativeAddress c.p.base 48)
  have stagedFrame46 : ResidentFrame c.footprint c.p.entry staged46 :=
    frameSet c frame13 .nextPC _ (by simp [ScratchRegister])
  have effectFrame46 : ResidentFrame c.footprint c.p.entry effect46 :=
    frameSet c stagedFrame46 .x10 _ (by simp [ScratchRegister])
  have frame14 : ResidentFrame c.footprint c.p.entry s14 :=
    frameSet c effectFrame46 .PC _ (by simp [ScratchRegister])
  have atPC46 : s13.regs.get? .PC = some (relativeAddress c.p.base 46) := by
    exact read_put _ .PC _
  have fetch46 : (fetch ()).run s13 = .ok (.F_RVC 0x4501) s13 := by
    rw [fetchAt c 46 (by decide) frame13 atPC46]
    simp only [highHalf, show 46 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute46 : (executeSite (.C_LI (0, r 10))).run staged46 = .ok (.Retire_Success ()) effect46 := by
    rfl
  have next46 : effect46.regs.get? .nextPC = some (relativeAddress c.p.base 48) := by
    simp [effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step46 : (retireFetched executeSite).run s13 = .ok true s14 :=
    retire_compressed executeSite 0x4501 (.C_LI (0, r 10)) (relativeAddress c.p.base 46) (relativeAddress c.p.base 48) atPC46
      fetch46 (decode46 s13 (zca_of_frame frame13.protectedFrame c.misa)) execute46 next46
  have trace46 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s14 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 46), none, none))
      (by simp only [observeAt, atPC46, bind, Option.bind]; rw [relativeDelta]; simp [staged46, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step46 k
  let staged48 := put s14 .nextPC ((relativeAddress c.p.base 48) + 2#64)
  let effect48 := put staged48 .nextPC c.p.target
  let s15 := put effect48 .PC c.p.target
  have stagedFrame48 : ResidentFrame c.footprint c.p.entry staged48 :=
    frameSet c frame14 .nextPC _ (by simp [ScratchRegister])
  have effectFrame48 : ResidentFrame c.footprint c.p.entry effect48 :=
    frameSet c stagedFrame48 .nextPC _ (by simp [ScratchRegister])
  have frame15 : ResidentFrame c.footprint c.p.entry s15 :=
    frameSet c effectFrame48 .PC _ (by simp [ScratchRegister])
  have atPC48 : s14.regs.get? .PC = some (relativeAddress c.p.base 48) := by
    exact read_put _ .PC _
  have fetch48 : (fetch ()).run s14 = .ok (.F_RVC 0x8082) s14 := by
    rw [fetchAt c 48 (by decide) frame14 atPC48]
    rfl
  have execute48 : (executeSite (.C_JR (r 1))).run staged48 = .ok (.Retire_Success ()) effect48 := by
    apply run_link_return staged48 _ _ (by simp [staged48, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame stagedFrame48.protectedFrame c.misa) (landingDisabled c stagedFrame48)
  have next48 : effect48.regs.get? .nextPC = some c.p.target := by
    simp [effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step48 : (retireFetched executeSite).run s14 = .ok true s15 :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 48) c.p.target atPC48
      fetch48 (decode48 s14 (zca_of_frame frame14.protectedFrame c.misa)) execute48 next48
  have trace48 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s15 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 48), none, none))
      (by simp only [observeAt, atPC48, bind, Option.bind]; rw [relativeDelta]; simp [staged48, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step48 k
  refine ⟨s15, ?_, ?_, ?_, ?_⟩
  · simpa only [expectedTrace, epoch, if_pos, if_neg, small, List.cons_append, List.nil_append] using
      trace0 (trace4 (trace6 (trace10 (trace14 (trace16 (trace20 (trace24 (trace26 (trace30 (trace32 (trace36 (trace42 (trace46 (trace48 (Fetched.done s15)))))))))))))))
  · simp only [referenceMemory, epoch, if_pos, if_neg, transition, halfWord, floorWord, compareFloorNat]
    change s15.mem = (patchWord (patchWord (patchWord (c.p.entry) (c.physical recoveryOffset) (nowWord c)) (c.physical thresholdOffset) half) (c.physical windowOffset) half).mem
    simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, effect46, staged46, effect48, staged48, putMem]
    apply patchMemCongr
    apply patchMemCongr
    apply patchMemCongr
    rfl
  · refine ⟨read_put _ .PC _, ?_, ?_⟩
    · simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, effect46, staged46, effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, status]
    · intro reg hp hn ha hb hc hd he hf
      simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect42, staged42, effect46, staged46, effect48, staged48, patchRegs, read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ ha, read_put_other _ .x11 reg _ hb, read_put_other _ .x12 reg _ hc,
        read_put_other _ .x13 reg _ hd, read_put_other _ .x14 reg _ he, read_put_other _ .x15 reg _ hf]
  · simp [expectedTrace, epoch, small]

private theorem replayBelowFloor (c : Context)
    (epoch : newEpoch (before c) (sentWord c))
    (small : ((before c).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 16 := by
  let half := (before c).window >>> 1
  have halfNat : half.toNat = (before c).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have compareFloor : (half.toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  have compareFloorNat : (((before c).window >>> 1).toNat < 2400) := compareFloor
  let s0 := c.p.entry
  have frame0 : ResidentFrame c.footprint c.p.entry s0 := resident_refl _ _
  let staged0 := put s0 .nextPC ((relativeAddress c.p.base 0) + 4#64)
  let effect0 := put staged0 .x15 ((c.p.conn + 2047))
  let s1 := put effect0 .PC (relativeAddress c.p.base 4)
  have stagedFrame0 : ResidentFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have effectFrame0 : ResidentFrame c.footprint c.p.entry effect0 :=
    frameSet c stagedFrame0 .x15 _ (by simp [ScratchRegister])
  have frame1 : ResidentFrame c.footprint c.p.entry s1 :=
    frameSet c effectFrame0 .PC _ (by simp [ScratchRegister])
  have atPC0 : s0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [s0, relativeAddress] using c.pc
  have fetch0 : (fetch ()).run s0 = .ok (.F_Base 0x7ff50793) s0 := by
    rw [fetchAt c 0 (by decide) frame0 atPC0]
    simp only [highHalf, show 0 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute0 : (executeSite (.ITYPE (2047, r 10, r 15, .ADDI))).run staged0 = .ok (.Retire_Success ()) effect0 := by
    apply addBase
    simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run s0 = .ok true s1 :=
    retire_base executeSite 0x7ff50793 (.ITYPE (2047, r 10, r 15, .ADDI)) (relativeAddress c.p.base 0) (relativeAddress c.p.base 4) atPC0
      fetch0 (decode0 s0 (landingDisabled c frame0)) execute0 next0
  have trace0 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s1 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 0), none, none))
      (by simp only [observeAt, atPC0, bind, Option.bind]; rw [relativeDelta]; simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step0 k
  let staged4 := put s1 .nextPC ((relativeAddress c.p.base 4) + 2#64)
  let effect4 := put staged4 .x11 ((sentWord c))
  let s2 := put effect4 .PC (relativeAddress c.p.base 6)
  have stagedFrame4 : ResidentFrame c.footprint c.p.entry staged4 :=
    frameSet c frame1 .nextPC _ (by simp [ScratchRegister])
  have effectFrame4 : ResidentFrame c.footprint c.p.entry effect4 :=
    frameSet c stagedFrame4 .x11 _ (by simp [ScratchRegister])
  have frame2 : ResidentFrame c.footprint c.p.entry s2 :=
    frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
  have atPC4 : s1.regs.get? .PC = some (relativeAddress c.p.base 4) := by
    exact read_put _ .PC _
  have fetch4 : (fetch ()).run s1 = .ok (.F_RVC 0x618c) s1 := by
    rw [fetchAt c 4 (by decide) frame1 atPC4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read4 : (rX_bits (r 11)).run staged4 = .ok c.p.sentPtr staged4 := by
    have atReg : staged4.regs.get? .x11 = some c.p.sentPtr := by simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x11 _ atReg]
  have execute4 : (executeSite (.C_LD (0, cr 3, cr 3))).run staged4 = .ok (.Retire_Success ()) effect4 := by
    apply execute_load4
    exact readMapped c (r 11) c.p.sentPtr 0 c.p.sentPtr (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inl rfl)
      (c.sentExtent.1) stagedFrame4 (fun _ _ => rfl) read4
  have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 6) := by
    simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step4 : (retireFetched executeSite).run s1 = .ok true s2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 6) atPC4
      fetch4 (decode4 s1 (zca_of_frame frame1.protectedFrame c.misa)) execute4 next4
  have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s2 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 4), some (c.p.sentPtr, 8), none))
      (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step4 k
  let staged6 := put s2 .nextPC ((relativeAddress c.p.base 6) + 4#64)
  let effect6 := put staged6 .x13 ((before c).recovery)
  let s3 := put effect6 .PC (relativeAddress c.p.base 10)
  have stagedFrame6 : ResidentFrame c.footprint c.p.entry staged6 :=
    frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
  have effectFrame6 : ResidentFrame c.footprint c.p.entry effect6 :=
    frameSet c stagedFrame6 .x13 _ (by simp [ScratchRegister])
  have frame3 : ResidentFrame c.footprint c.p.entry s3 :=
    frameSet c effectFrame6 .PC _ (by simp [ScratchRegister])
  have atPC6 : s2.regs.get? .PC = some (relativeAddress c.p.base 6) := by
    exact read_put _ .PC _
  have fetch6 : (fetch ()).run s2 = .ok (.F_Base 0x0c97b683) s2 := by
    rw [fetchAt c 6 (by decide) frame2 atPC6]
    simp only [highHalf, show 6 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read6 : (rX_bits (r 15)).run staged6 = .ok (c.p.conn + 2047) staged6 := by
    have atReg : staged6.regs.get? .x15 = some (c.p.conn + 2047) := by simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged6 .x15 _ atReg]
  have execute6 : (executeSite (.LOAD (201, r 15, r 13, false, 8))).run staged6 = .ok (.Retire_Success ()) effect6 := by
    apply execute_load6
    exact readMapped c (r 15) (c.p.conn + 2047) 201 (c.p.conn + recoveryOffset) (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inr (Or.inl rfl)))
      (alignedOffset c.p.conn 0x8c8 c.stateExtent.1 (by decide)) stagedFrame6 (fun _ _ => rfl) read6
  have next6 : effect6.regs.get? .nextPC = some (relativeAddress c.p.base 10) := by
    simp [effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step6 : (retireFetched executeSite).run s2 = .ok true s3 :=
    retire_base executeSite 0x0c97b683 (.LOAD (201, r 15, r 13, false, 8)) (relativeAddress c.p.base 6) (relativeAddress c.p.base 10) atPC6
      fetch6 (decode6 s2 (landingDisabled c frame2)) execute6 next6
  have trace6 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 6), some ((c.p.conn + recoveryOffset), 8), none))
      (by simp only [observeAt, atPC6, bind, Option.bind]; rw [relativeDelta]; simp [staged6, s2, s1, s0, effect0, staged0, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step6 k
  let staged10 := put s3 .nextPC ((relativeAddress c.p.base 10) + 4#64)
  let effect10 := staged10
  let s4 := put effect10 .PC (relativeAddress c.p.base 14)
  have stagedFrame10 : ResidentFrame c.footprint c.p.entry staged10 :=
    frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
  have effectFrame10 : ResidentFrame c.footprint c.p.entry effect10 :=
    stagedFrame10
  have frame4 : ResidentFrame c.footprint c.p.entry s4 :=
    frameSet c effectFrame10 .PC _ (by simp [ScratchRegister])
  have atPC10 : s3.regs.get? .PC = some (relativeAddress c.p.base 10) := by
    exact read_put _ .PC _
  have fetch10 : (fetch ()).run s3 = .ok (.F_Base 0x02b6f263) s3 := by
    rw [fetchAt c 10 (by decide) frame3 atPC10]
    simp only [highHalf, show 10 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have left10 : (rX_bits (r 13)).run staged10 = .ok ((before c).recovery) staged10 := by
    have atReg : staged10.regs.get? .x13 = some ((before c).recovery) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x13 _ atReg]
  have right10 : (rX_bits (r 11)).run staged10 = .ok (sentWord c) staged10 := by
    have atReg : staged10.regs.get? .x11 = some (sentWord c) := by simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x11 _ atReg]
  have jump10 : (relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13) = relativeAddress c.p.base 46 := by
    simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
  have align10 : Sail.BitVec.access ((relativeAddress c.p.base 10) + sign_extend (m := 64) (36 : BitVec 13)) 0 = 0#1 := by
    rw [jump10]
    exact c.codeAligned 46 (by decide)
  have condition10 : ¬ ((sentWord c).toNat ≤ ((before c).recovery).toNat) := by
    have h : ((before c).recovery.toNat < (sentWord c).toNat) := epoch
    omega
  have execute10 : (executeSite (.BTYPE (36, r 11, r 13, .BGEU))).run staged10 = .ok (.Retire_Success ()) effect10 := by
    have known : staged10.regs.get? .PC = some (relativeAddress c.p.base 10) := by
      simpa only [staged10, read_put_other _ .nextPC .PC _ (by decide)] using atPC10
    have h := branchGE staged10 (relativeAddress c.p.base 10) 36 11 ((before c).recovery) (sentWord c) known left10 right10
      align10 (zca_of_frame stagedFrame10.protectedFrame c.misa)
    simpa only [executeSite, effect10, if_neg condition10, jump10] using h
  have next10 : effect10.regs.get? .nextPC = some (relativeAddress c.p.base 14) := by
    simp [effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step10 : (retireFetched executeSite).run s3 = .ok true s4 :=
    retire_base executeSite 0x02b6f263 (.BTYPE (36, r 11, r 13, .BGEU)) (relativeAddress c.p.base 10) (relativeAddress c.p.base 14) atPC10
      fetch10 (decode10 s3 (landingDisabled c frame3)) execute10 next10
  have trace10 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 10), none, none))
      (by simp only [observeAt, atPC10, bind, Option.bind]; rw [relativeDelta]; simp [staged10, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step10 k
  let staged14 := put s4 .nextPC ((relativeAddress c.p.base 14) + 2#64)
  let effect14 := put staged14 .x12 ((nowWord c))
  let s5 := put effect14 .PC (relativeAddress c.p.base 16)
  have stagedFrame14 : ResidentFrame c.footprint c.p.entry staged14 :=
    frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
  have effectFrame14 : ResidentFrame c.footprint c.p.entry effect14 :=
    frameSet c stagedFrame14 .x12 _ (by simp [ScratchRegister])
  have frame5 : ResidentFrame c.footprint c.p.entry s5 :=
    frameSet c effectFrame14 .PC _ (by simp [ScratchRegister])
  have atPC14 : s4.regs.get? .PC = some (relativeAddress c.p.base 14) := by
    exact read_put _ .PC _
  have fetch14 : (fetch ()).run s4 = .ok (.F_RVC 0x6210) s4 := by
    rw [fetchAt c 14 (by decide) frame4 atPC14]
    simp only [highHalf, show 14 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read14 : (rX_bits (r 12)).run staged14 = .ok c.p.nowPtr staged14 := by
    have atReg : staged14.regs.get? .x12 = some c.p.nowPtr := by simp [staged14, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged14 .x12 _ atReg]
  have execute14 : (executeSite (.C_LD (0, cr 4, cr 4))).run staged14 = .ok (.Retire_Success ()) effect14 := by
    apply execute_load14
    exact readMapped c (r 12) c.p.nowPtr 0 c.p.nowPtr (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inl rfl))
      (c.nowExtent.1) stagedFrame14 (fun _ _ => rfl) read14
  have next14 : effect14.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
    simp [effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step14 : (retireFetched executeSite).run s4 = .ok true s5 :=
    retire_compressed executeSite 0x6210 (.C_LD (0, cr 4, cr 4)) (relativeAddress c.p.base 14) (relativeAddress c.p.base 16) atPC14
      fetch14 (decode14 s4 (zca_of_frame frame4.protectedFrame c.misa)) execute14 next14
  have trace14 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 14), some (c.p.nowPtr, 8), none))
      (by simp only [observeAt, atPC14, bind, Option.bind]; rw [relativeDelta]; simp [staged14, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step14 k
  let staged16 := put s5 .nextPC ((relativeAddress c.p.base 16) + 4#64)
  let effect16 := patchWord staged16 (c.physical recoveryOffset) ((nowWord c))
  let s6 := put effect16 .PC (relativeAddress c.p.base 20)
  have stagedFrame16 : ResidentFrame c.footprint c.p.entry staged16 :=
    frameSet c frame5 .nextPC _ (by simp [ScratchRegister])
  have effectFrame16 : ResidentFrame c.footprint c.p.entry effect16 :=
    frameStore c stagedFrame16 recoveryOffset _ (Or.inl rfl)
  have frame6 : ResidentFrame c.footprint c.p.entry s6 :=
    frameSet c effectFrame16 .PC _ (by simp [ScratchRegister])
  have atPC16 : s5.regs.get? .PC = some (relativeAddress c.p.base 16) := by
    exact read_put _ .PC _
  have fetch16 : (fetch ()).run s5 = .ok (.F_Base 0x0cc7b4a3) s5 := by
    rw [fetchAt c 16 (by decide) frame5 atPC16]
    simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue16 : (rX_bits (r 12)).run staged16 = .ok ((nowWord c)) staged16 := by
    have atReg : staged16.regs.get? .x12 = some ((nowWord c)) := by simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged16 .x12 _ atReg]
  have execute16 : (executeSite (.STORE (201, r 12, r 15, 8))).run staged16 = .ok (.Retire_Success ()) effect16 := by
    apply writeMapped c 12 201 recoveryOffset ((nowWord c)) (Or.inl rfl)
    · simp [BitVec.add_assoc, recoveryOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8c8 c.stateExtent.1 (by decide)
    · exact stagedFrame16
    · simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue16
  have next16 : effect16.regs.get? .nextPC = some (relativeAddress c.p.base 20) := by
    simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeSite).run s5 = .ok true s6 :=
    retire_base executeSite 0x0cc7b4a3 (.STORE (201, r 12, r 15, 8)) (relativeAddress c.p.base 16) (relativeAddress c.p.base 20) atPC16
      fetch16 (decode16 s5 (landingDisabled c frame5)) execute16 next16
  have trace16 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s6 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 16), none, some ((c.p.conn + recoveryOffset), 8)))
      (by simp only [observeAt, atPC16, bind, Option.bind]; rw [relativeDelta]; simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step16 k
  let staged20 := put s6 .nextPC ((relativeAddress c.p.base 20) + 4#64)
  let effect20 := put staged20 .x13 ((before c).window)
  let s7 := put effect20 .PC (relativeAddress c.p.base 24)
  have stagedFrame20 : ResidentFrame c.footprint c.p.entry staged20 :=
    frameSet c frame6 .nextPC _ (by simp [ScratchRegister])
  have effectFrame20 : ResidentFrame c.footprint c.p.entry effect20 :=
    frameSet c stagedFrame20 .x13 _ (by simp [ScratchRegister])
  have frame7 : ResidentFrame c.footprint c.p.entry s7 :=
    frameSet c effectFrame20 .PC _ (by simp [ScratchRegister])
  have atPC20 : s6.regs.get? .PC = some (relativeAddress c.p.base 20) := by
    exact read_put _ .PC _
  have fetch20 : (fetch ()).run s6 = .ok (.F_Base 0x0b97b683) s6 := by
    rw [fetchAt c 20 (by decide) frame6 atPC20]
    simp only [highHalf, show 20 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have read20 : (rX_bits (r 15)).run staged20 = .ok (c.p.conn + 2047) staged20 := by
    have atReg : staged20.regs.get? .x15 = some (c.p.conn + 2047) := by simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged20 .x15 _ atReg]
  have unchangedWindow20 : WordUnchanged c.p.entry staged20 (c.physicalRead (c.p.conn + windowOffset)) := by
    rw [c.windowBacking]
    intro i hi
    simp only [staged20, s6, effect16, staged16, putMem]
    rw [patchWord_outside]
    · rfl
    · intro j hj equals
      exact c.distinctWords windowOffset recoveryOffset (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (by decide) i hi j hj (BitVec.eq_of_toNat_eq equals)
  have execute20 : (executeSite (.LOAD (185, r 15, r 13, false, 8))).run staged20 = .ok (.Retire_Success ()) effect20 := by
    apply execute_load20
    exact readMapped c (r 15) (c.p.conn + 2047) 185 (c.p.conn + windowOffset) (by simp [BitVec.add_assoc, recoveryOffset, windowOffset]) (Or.inr (Or.inr (Or.inr rfl)))
      (alignedOffset c.p.conn 0x8b8 c.stateExtent.1 (by decide)) stagedFrame20 unchangedWindow20 read20
  have next20 : effect20.regs.get? .nextPC = some (relativeAddress c.p.base 24) := by
    simp [effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step20 : (retireFetched executeSite).run s6 = .ok true s7 :=
    retire_base executeSite 0x0b97b683 (.LOAD (185, r 15, r 13, false, 8)) (relativeAddress c.p.base 20) (relativeAddress c.p.base 24) atPC20
      fetch20 (decode20 s6 (landingDisabled c frame6)) execute20 next20
  have trace20 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s7 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 20), some ((c.p.conn + windowOffset), 8), none))
      (by simp only [observeAt, atPC20, bind, Option.bind]; rw [relativeDelta]; simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step20 k
  let staged24 := put s7 .nextPC ((relativeAddress c.p.base 24) + 2#64)
  let effect24 := put staged24 .x13 (half)
  let s8 := put effect24 .PC (relativeAddress c.p.base 26)
  have stagedFrame24 : ResidentFrame c.footprint c.p.entry staged24 :=
    frameSet c frame7 .nextPC _ (by simp [ScratchRegister])
  have effectFrame24 : ResidentFrame c.footprint c.p.entry effect24 :=
    frameSet c stagedFrame24 .x13 _ (by simp [ScratchRegister])
  have frame8 : ResidentFrame c.footprint c.p.entry s8 :=
    frameSet c effectFrame24 .PC _ (by simp [ScratchRegister])
  have atPC24 : s7.regs.get? .PC = some (relativeAddress c.p.base 24) := by
    exact read_put _ .PC _
  have fetch24 : (fetch ()).run s7 = .ok (.F_RVC 0x8285) s7 := by
    rw [fetchAt c 24 (by decide) frame7 atPC24]
    simp only [highHalf, show 24 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute24 : (executeSite (.C_SRLI (1, cr 5))).run staged24 = .ok (.Retire_Success ()) effect24 := by
    apply shiftHalf
    simp [staged24, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next24 : effect24.regs.get? .nextPC = some (relativeAddress c.p.base 26) := by
    simp [effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step24 : (retireFetched executeSite).run s7 = .ok true s8 :=
    retire_compressed executeSite 0x8285 (.C_SRLI (1, cr 5)) (relativeAddress c.p.base 24) (relativeAddress c.p.base 26) atPC24
      fetch24 (decode24 s7 (zca_of_frame frame7.protectedFrame c.misa)) execute24 next24
  have trace24 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s8 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 24), none, none))
      (by simp only [observeAt, atPC24, bind, Option.bind]; rw [relativeDelta]; simp [staged24, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step24 k
  let staged26 := put s8 .nextPC ((relativeAddress c.p.base 26) + 4#64)
  let effect26 := patchWord staged26 (c.physical thresholdOffset) (half)
  let s9 := put effect26 .PC (relativeAddress c.p.base 30)
  have stagedFrame26 : ResidentFrame c.footprint c.p.entry staged26 :=
    frameSet c frame8 .nextPC _ (by simp [ScratchRegister])
  have effectFrame26 : ResidentFrame c.footprint c.p.entry effect26 :=
    frameStore c stagedFrame26 thresholdOffset _ (Or.inr (Or.inr rfl))
  have frame9 : ResidentFrame c.footprint c.p.entry s9 :=
    frameSet c effectFrame26 .PC _ (by simp [ScratchRegister])
  have atPC26 : s8.regs.get? .PC = some (relativeAddress c.p.base 26) := by
    exact read_put _ .PC _
  have fetch26 : (fetch ()).run s8 = .ok (.F_Base 0x0cd7b0a3) s8 := by
    rw [fetchAt c 26 (by decide) frame8 atPC26]
    simp only [highHalf, show 26 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue26 : (rX_bits (r 13)).run staged26 = .ok (half) staged26 := by
    have atReg : staged26.regs.get? .x13 = some (half) := by simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged26 .x13 _ atReg]
  have execute26 : (executeSite (.STORE (193, r 13, r 15, 8))).run staged26 = .ok (.Retire_Success ()) effect26 := by
    apply writeMapped c 13 193 thresholdOffset (half) (Or.inr (Or.inr rfl))
    · simp [BitVec.add_assoc, thresholdOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8c0 c.stateExtent.1 (by decide)
    · exact stagedFrame26
    · simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue26
  have next26 : effect26.regs.get? .nextPC = some (relativeAddress c.p.base 30) := by
    simp [effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step26 : (retireFetched executeSite).run s8 = .ok true s9 :=
    retire_base executeSite 0x0cd7b0a3 (.STORE (193, r 13, r 15, 8)) (relativeAddress c.p.base 26) (relativeAddress c.p.base 30) atPC26
      fetch26 (decode26 s8 (landingDisabled c frame8)) execute26 next26
  have trace26 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s9 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 26), none, some ((c.p.conn + thresholdOffset), 8)))
      (by simp only [observeAt, atPC26, bind, Option.bind]; rw [relativeDelta]; simp [staged26, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step26 k
  let staged30 := put s9 .nextPC ((relativeAddress c.p.base 30) + 2#64)
  let effect30 := put staged30 .x14 (4096)
  let s10 := put effect30 .PC (relativeAddress c.p.base 32)
  have stagedFrame30 : ResidentFrame c.footprint c.p.entry staged30 :=
    frameSet c frame9 .nextPC _ (by simp [ScratchRegister])
  have effectFrame30 : ResidentFrame c.footprint c.p.entry effect30 :=
    frameSet c stagedFrame30 .x14 _ (by simp [ScratchRegister])
  have frame10 : ResidentFrame c.footprint c.p.entry s10 :=
    frameSet c effectFrame30 .PC _ (by simp [ScratchRegister])
  have atPC30 : s9.regs.get? .PC = some (relativeAddress c.p.base 30) := by
    exact read_put _ .PC _
  have fetch30 : (fetch ()).run s9 = .ok (.F_RVC 0x6705) s9 := by
    rw [fetchAt c 30 (by decide) frame9 atPC30]
    simp only [highHalf, show 30 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute30 : (executeSite (.C_LUI (1, r 14))).run staged30 = .ok (.Retire_Success ()) effect30 := by
    rfl
  have next30 : effect30.regs.get? .nextPC = some (relativeAddress c.p.base 32) := by
    simp [effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step30 : (retireFetched executeSite).run s9 = .ok true s10 :=
    retire_compressed executeSite 0x6705 (.C_LUI (1, r 14)) (relativeAddress c.p.base 30) (relativeAddress c.p.base 32) atPC30
      fetch30 (decode30 s9 (zca_of_frame frame9.protectedFrame c.misa)) execute30 next30
  have trace30 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s10 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 30), none, none))
      (by simp only [observeAt, atPC30, bind, Option.bind]; rw [relativeDelta]; simp [staged30, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step30 k
  let staged32 := put s10 .nextPC ((relativeAddress c.p.base 32) + 4#64)
  let effect32 := put staged32 .x14 (2400)
  let s11 := put effect32 .PC (relativeAddress c.p.base 36)
  have stagedFrame32 : ResidentFrame c.footprint c.p.entry staged32 :=
    frameSet c frame10 .nextPC _ (by simp [ScratchRegister])
  have effectFrame32 : ResidentFrame c.footprint c.p.entry effect32 :=
    frameSet c stagedFrame32 .x14 _ (by simp [ScratchRegister])
  have frame11 : ResidentFrame c.footprint c.p.entry s11 :=
    frameSet c effectFrame32 .PC _ (by simp [ScratchRegister])
  have atPC32 : s10.regs.get? .PC = some (relativeAddress c.p.base 32) := by
    exact read_put _ .PC _
  have fetch32 : (fetch ()).run s10 = .ok (.F_Base 0x96070713) s10 := by
    rw [fetchAt c 32 (by decide) frame10 atPC32]
    simp only [highHalf, show 32 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute32 : (executeSite (.ITYPE (2400, r 14, r 14, .ADDI))).run staged32 = .ok (.Retire_Success ()) effect32 := by
    apply subtractFrom4096
    simp [staged32, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next32 : effect32.regs.get? .nextPC = some (relativeAddress c.p.base 36) := by
    simp [effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step32 : (retireFetched executeSite).run s10 = .ok true s11 :=
    retire_base executeSite 0x96070713 (.ITYPE (2400, r 14, r 14, .ADDI)) (relativeAddress c.p.base 32) (relativeAddress c.p.base 36) atPC32
      fetch32 (decode32 s10 (landingDisabled c frame10)) execute32 next32
  have trace32 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s11 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 32), none, none))
      (by simp only [observeAt, atPC32, bind, Option.bind]; rw [relativeDelta]; simp [staged32, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step32 k
  let staged36 := put s11 .nextPC ((relativeAddress c.p.base 36) + 4#64)
  let effect36 := staged36
  let s12 := put effect36 .PC (relativeAddress c.p.base 40)
  have stagedFrame36 : ResidentFrame c.footprint c.p.entry staged36 :=
    frameSet c frame11 .nextPC _ (by simp [ScratchRegister])
  have effectFrame36 : ResidentFrame c.footprint c.p.entry effect36 :=
    stagedFrame36
  have frame12 : ResidentFrame c.footprint c.p.entry s12 :=
    frameSet c effectFrame36 .PC _ (by simp [ScratchRegister])
  have atPC36 : s11.regs.get? .PC = some (relativeAddress c.p.base 36) := by
    exact read_put _ .PC _
  have fetch36 : (fetch ()).run s11 = .ok (.F_Base 0x00e6f363) s11 := by
    rw [fetchAt c 36 (by decide) frame11 atPC36]
    simp only [highHalf, show 36 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have left36 : (rX_bits (r 13)).run staged36 = .ok (half) staged36 := by
    have atReg : staged36.regs.get? .x13 = some (half) := by simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged36 .x13 _ atReg]
  have right36 : (rX_bits (r 14)).run staged36 = .ok (2400) staged36 := by
    have atReg : staged36.regs.get? .x14 = some (2400) := by simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged36 .x14 _ atReg]
  have jump36 : (relativeAddress c.p.base 36) + sign_extend (m := 64) (6 : BitVec 13) = relativeAddress c.p.base 42 := by
    simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
  have align36 : Sail.BitVec.access ((relativeAddress c.p.base 36) + sign_extend (m := 64) (6 : BitVec 13)) 0 = 0#1 := by
    rw [jump36]
    exact c.codeAligned 42 (by decide)
  have condition36 : ¬ ((2400#64).toNat ≤ (half).toNat) := by
    change ¬ (2400 ≤ half.toNat)
    omega
  have execute36 : (executeSite (.BTYPE (6, r 14, r 13, .BGEU))).run staged36 = .ok (.Retire_Success ()) effect36 := by
    have known : staged36.regs.get? .PC = some (relativeAddress c.p.base 36) := by
      simpa only [staged36, read_put_other _ .nextPC .PC _ (by decide)] using atPC36
    have h := branchGE staged36 (relativeAddress c.p.base 36) 6 14 (half) (2400) known left36 right36
      align36 (zca_of_frame stagedFrame36.protectedFrame c.misa)
    unfold executeSite
    rw [h]
    split
    · rename_i contrary
      exact False.elim (condition36 contrary)
    · rfl
  have next36 : effect36.regs.get? .nextPC = some (relativeAddress c.p.base 40) := by
    simp [effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step36 : (retireFetched executeSite).run s11 = .ok true s12 :=
    retire_base executeSite 0x00e6f363 (.BTYPE (6, r 14, r 13, .BGEU)) (relativeAddress c.p.base 36) (relativeAddress c.p.base 40) atPC36
      fetch36 (decode36 s11 (landingDisabled c frame11)) execute36 next36
  have trace36 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s12 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 36), none, none))
      (by simp only [observeAt, atPC36, bind, Option.bind]; rw [relativeDelta]; simp [staged36, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step36 k
  let staged40 := put s12 .nextPC ((relativeAddress c.p.base 40) + 2#64)
  let effect40 := put staged40 .x13 (2400)
  let s13 := put effect40 .PC (relativeAddress c.p.base 42)
  have stagedFrame40 : ResidentFrame c.footprint c.p.entry staged40 :=
    frameSet c frame12 .nextPC _ (by simp [ScratchRegister])
  have effectFrame40 : ResidentFrame c.footprint c.p.entry effect40 :=
    frameSet c stagedFrame40 .x13 _ (by simp [ScratchRegister])
  have frame13 : ResidentFrame c.footprint c.p.entry s13 :=
    frameSet c effectFrame40 .PC _ (by simp [ScratchRegister])
  have atPC40 : s12.regs.get? .PC = some (relativeAddress c.p.base 40) := by
    exact read_put _ .PC _
  have fetch40 : (fetch ()).run s12 = .ok (.F_RVC 0x86ba) s12 := by
    rw [fetchAt c 40 (by decide) frame12 atPC40]
    simp only [highHalf, show 40 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute40 : (executeSite (.C_MV (r 13, r 14))).run staged40 = .ok (.Retire_Success ()) effect40 := by
    apply moveMinimum
    simp [staged40, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
  have next40 : effect40.regs.get? .nextPC = some (relativeAddress c.p.base 42) := by
    simp [effect40, staged40, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step40 : (retireFetched executeSite).run s12 = .ok true s13 :=
    retire_compressed executeSite 0x86ba (.C_MV (r 13, r 14)) (relativeAddress c.p.base 40) (relativeAddress c.p.base 42) atPC40
      fetch40 (decode40 s12 (zca_of_frame frame12.protectedFrame c.misa)) execute40 next40
  have trace40 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s13 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 40), none, none))
      (by simp only [observeAt, atPC40, bind, Option.bind]; rw [relativeDelta]; simp [staged40, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step40 k
  let staged42 := put s13 .nextPC ((relativeAddress c.p.base 42) + 4#64)
  let effect42 := patchWord staged42 (c.physical windowOffset) (2400)
  let s14 := put effect42 .PC (relativeAddress c.p.base 46)
  have stagedFrame42 : ResidentFrame c.footprint c.p.entry staged42 :=
    frameSet c frame13 .nextPC _ (by simp [ScratchRegister])
  have effectFrame42 : ResidentFrame c.footprint c.p.entry effect42 :=
    frameStore c stagedFrame42 windowOffset _ (Or.inr (Or.inl rfl))
  have frame14 : ResidentFrame c.footprint c.p.entry s14 :=
    frameSet c effectFrame42 .PC _ (by simp [ScratchRegister])
  have atPC42 : s13.regs.get? .PC = some (relativeAddress c.p.base 42) := by
    exact read_put _ .PC _
  have fetch42 : (fetch ()).run s13 = .ok (.F_Base 0x0ad7bca3) s13 := by
    rw [fetchAt c 42 (by decide) frame13 atPC42]
    simp only [highHalf, show 42 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have storeValue42 : (rX_bits (r 13)).run staged42 = .ok (2400) staged42 := by
    have atReg : staged42.regs.get? .x13 = some (2400) := by simp [staged42, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged42 .x13 _ atReg]
  have execute42 : (executeSite (.STORE (185, r 13, r 15, 8))).run staged42 = .ok (.Retire_Success ()) effect42 := by
    apply writeMapped c 13 185 windowOffset (2400) (Or.inr (Or.inl rfl))
    · simp [BitVec.add_assoc, windowOffset, sign_extend, Sail.BitVec.signExtend]
    · exact alignedOffset c.p.conn 0x8b8 c.stateExtent.1 (by decide)
    · exact stagedFrame42
    · simp [staged42, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]
    · exact storeValue42
  have next42 : effect42.regs.get? .nextPC = some (relativeAddress c.p.base 46) := by
    simp [effect42, staged42, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step42 : (retireFetched executeSite).run s13 = .ok true s14 :=
    retire_base executeSite 0x0ad7bca3 (.STORE (185, r 13, r 15, 8)) (relativeAddress c.p.base 42) (relativeAddress c.p.base 46) atPC42
      fetch42 (decode42 s13 (landingDisabled c frame13)) execute42 next42
  have trace42 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s14 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 42), none, some ((c.p.conn + windowOffset), 8)))
      (by simp only [observeAt, atPC42, bind, Option.bind]; rw [relativeDelta]; simp [staged42, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step42 k
  let staged46 := put s14 .nextPC ((relativeAddress c.p.base 46) + 2#64)
  let effect46 := put staged46 .x10 (0)
  let s15 := put effect46 .PC (relativeAddress c.p.base 48)
  have stagedFrame46 : ResidentFrame c.footprint c.p.entry staged46 :=
    frameSet c frame14 .nextPC _ (by simp [ScratchRegister])
  have effectFrame46 : ResidentFrame c.footprint c.p.entry effect46 :=
    frameSet c stagedFrame46 .x10 _ (by simp [ScratchRegister])
  have frame15 : ResidentFrame c.footprint c.p.entry s15 :=
    frameSet c effectFrame46 .PC _ (by simp [ScratchRegister])
  have atPC46 : s14.regs.get? .PC = some (relativeAddress c.p.base 46) := by
    exact read_put _ .PC _
  have fetch46 : (fetch ()).run s14 = .ok (.F_RVC 0x4501) s14 := by
    rw [fetchAt c 46 (by decide) frame14 atPC46]
    simp only [highHalf, show 46 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute46 : (executeSite (.C_LI (0, r 10))).run staged46 = .ok (.Retire_Success ()) effect46 := by
    rfl
  have next46 : effect46.regs.get? .nextPC = some (relativeAddress c.p.base 48) := by
    simp [effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step46 : (retireFetched executeSite).run s14 = .ok true s15 :=
    retire_compressed executeSite 0x4501 (.C_LI (0, r 10)) (relativeAddress c.p.base 46) (relativeAddress c.p.base 48) atPC46
      fetch46 (decode46 s14 (zca_of_frame frame14.protectedFrame c.misa)) execute46 next46
  have trace46 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s15 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 46), none, none))
      (by simp only [observeAt, atPC46, bind, Option.bind]; rw [relativeDelta]; simp [staged46, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step46 k
  let staged48 := put s15 .nextPC ((relativeAddress c.p.base 48) + 2#64)
  let effect48 := put staged48 .nextPC c.p.target
  let s16 := put effect48 .PC c.p.target
  have stagedFrame48 : ResidentFrame c.footprint c.p.entry staged48 :=
    frameSet c frame15 .nextPC _ (by simp [ScratchRegister])
  have effectFrame48 : ResidentFrame c.footprint c.p.entry effect48 :=
    frameSet c stagedFrame48 .nextPC _ (by simp [ScratchRegister])
  have frame16 : ResidentFrame c.footprint c.p.entry s16 :=
    frameSet c effectFrame48 .PC _ (by simp [ScratchRegister])
  have atPC48 : s15.regs.get? .PC = some (relativeAddress c.p.base 48) := by
    exact read_put _ .PC _
  have fetch48 : (fetch ()).run s15 = .ok (.F_RVC 0x8082) s15 := by
    rw [fetchAt c 48 (by decide) frame15 atPC48]
    rfl
  have execute48 : (executeSite (.C_JR (r 1))).run staged48 = .ok (.Retire_Success ()) effect48 := by
    apply run_link_return staged48 _ _ (by simp [staged48, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame stagedFrame48.protectedFrame c.misa) (landingDisabled c stagedFrame48)
  have next48 : effect48.regs.get? .nextPC = some c.p.target := by
    simp [effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step48 : (retireFetched executeSite).run s15 = .ok true s16 :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 48) c.p.target atPC48
      fetch48 (decode48 s15 (zca_of_frame frame15.protectedFrame c.misa)) execute48 next48
  have trace48 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s16 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 48), none, none))
      (by simp only [observeAt, atPC48, bind, Option.bind]; rw [relativeDelta]; simp [staged48, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, effect46, staged46, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.sent, c.clock, c.pc, c.ra,
        recoveryOffset, thresholdOffset, windowOffset, BitVec.add_assoc]) step48 k
  refine ⟨s16, ?_, ?_, ?_, ?_⟩
  · simpa only [expectedTrace, epoch, if_pos, if_neg, small, List.cons_append, List.nil_append] using
      trace0 (trace4 (trace6 (trace10 (trace14 (trace16 (trace20 (trace24 (trace26 (trace30 (trace32 (trace36 (trace40 (trace42 (trace46 (trace48 (Fetched.done s16))))))))))))))))
  · simp only [referenceMemory, epoch, if_pos, if_neg, transition, halfWord, floorWord, compareFloorNat]
    change s16.mem = (patchWord (patchWord (patchWord (c.p.entry) (c.physical recoveryOffset) (nowWord c)) (c.physical thresholdOffset) half) (c.physical windowOffset) 2400).mem
    simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, effect46, staged46, effect48, staged48, putMem]
    apply patchMemCongr
    apply patchMemCongr
    apply patchMemCongr
    rfl
  · refine ⟨read_put _ .PC _, ?_, ?_⟩
    · simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, effect46, staged46, effect48, staged48, patchRegs, put, Std.ExtDHashMap.get?_insert, status]
    · intro reg hp hn ha hb hc hd he hf
      simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, effect0, staged0, effect4, staged4, effect6, staged6, effect10, staged10, effect14, staged14, effect16, staged16, effect20, staged20, effect24, staged24, effect26, staged26, effect30, staged30, effect32, staged32, effect36, staged36, effect40, staged40, effect42, staged42, effect46, staged46, effect48, staged48, patchRegs, read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ ha, read_put_other _ .x11 reg _ hb, read_put_other _ .x12 reg _ hc,
        read_put_other _ .x13 reg _ hd, read_put_other _ .x14 reg _ he, read_put_other _ .x15 reg _ hf]
  · simp [expectedTrace, epoch, small]


theorem contract : Contract := by
  intro c
  by_cases epoch : newEpoch (before c) (sentWord c)
  · by_cases small : (before c).window.toNat / 2 < minimumWindow
    · exact replayBelowFloor c epoch small
    · exact replayAboveFloor c epoch small
  · exact replayNoReaction c epoch

theorem quic_cc_lost.equal : Expected := by
  constructor <;> exact contract

theorem quic_cc_lost.mutates_recovery : RecoveryMutation := by
  intro c i hi epoch changed
  obtain ⟨t, path, memory, returned, _⟩ := contract c
  refine ⟨t, path, returned, fun unchanged => changed ?_⟩
  have equal := (unchanged i hi).symm
  rw [memory] at equal
  simp only [referenceMemory, epoch, if_pos, transition] at equal
  rw [patchWord_outside, patchWord_outside, patchWord_byte _ _ _ _ hi] at equal
  · exact equal
  · intro j hj equals
    exact c.distinctWords recoveryOffset thresholdOffset (Or.inl rfl) (Or.inr (Or.inr rfl))
      (by decide) i hi j hj (BitVec.eq_of_toNat_eq equals)
  · intro j hj equals
    exact c.distinctWords recoveryOffset windowOffset (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by decide) i hi j hj (BitVec.eq_of_toNat_eq equals)

end Quic.CCLost.RISCV64
