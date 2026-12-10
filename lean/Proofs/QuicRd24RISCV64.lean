import Requirements.QuicRd24RISCV64
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Rd24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option pp.maxSteps 100
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6194).run s = .ok (.C_LD (0, cr 3, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x470d).run s = .ok (.C_LI (3, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e6ef63).run s = .ok (.BTYPE (30, r 14, r 13, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00054683).run s = .ok (.LOAD (0, r 10, r 13, true, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00154703).run s = .ok (.LOAD (1, r 10, r 14, true, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00254783).run s = .ok (.LOAD (2, r 10, r 15, true, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x06c2).run s = .ok (.C_SLLI (16, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode22 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x0722).run s = .ok (.C_SLLI (8, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode24 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8ed9).run s = .ok (.C_OR (cr 5, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode26 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8edd).run s = .ok (.C_OR (cr 5, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode28 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe214).run s = .ok (.C_SD (0, cr 4, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode30 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode34 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4509).run s = .ok (.C_LI (2, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode36 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem loadCount (s : RAMMachine) (data : BitVec 64)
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

private theorem loadByte0 (s : RAMMachine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (0 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 13) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x13 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

private theorem loadByte1 (s : RAMMachine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (1 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 1 (r 10) (r 14) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x14 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

private theorem loadByte2 (s : RAMMachine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (2 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 2 (r 10) (r 15) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x15 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

private theorem execute_shift16 (s : RAMMachine) (v : BitVec 64) (known : s.regs.get? .x13 = some v) :
    (execute_SHIFTIOP 16 (r 13) (r 13) .SLLI).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x13 (v <<< 16)) := by
  have read : (rX_bits (r 13)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

private theorem execute_shift8 (s : RAMMachine) (v : BitVec 64) (known : s.regs.get? .x14 = some v) :
    (execute_SHIFTIOP 8 (r 14) (r 14) .SLLI).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x14 (v <<< 8)) := by
  have read : (rX_bits (r 14)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

private theorem execute_or6 (s : RAMMachine) (a b : BitVec 64)
    (ha : s.regs.get? .x13 = some a) (hb : s.regs.get? .x14 = some b) :
    (execute_RTYPE (r 14) (r 13) (r 13) .OR).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x13 (a ||| b)) := by
  have ra : (rX_bits (r 13)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 a ha]
  have rb : (rX_bits (r 14)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 b hb]
  simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
  rfl

private theorem execute_or7 (s : RAMMachine) (a b : BitVec 64)
    (ha : s.regs.get? .x13 = some a) (hb : s.regs.get? .x15 = some b) :
    (execute_RTYPE (r 15) (r 13) (r 13) .OR).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x13 (a ||| b)) := by
  have ra : (rX_bits (r 13)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 a ha]
  have rb : (rX_bits (r 15)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 b hb]
  simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
  rfl

private theorem execute_store64 (s t : RAMMachine) (reg : BitVec 5) (imm : BitVec 12) (data : BitVec 64)
    (read : (rX_bits (r reg)).run s = .ok data s)
    (write : (vmem_write (r 12) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r reg) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege


private theorem readMappedWord (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate : Address)
    (scope : c.scope (pointer + immediate) 8 (.Load .Data))
    (initial : OrdinaryRead c.map c.p.entry (pointer + immediate) 8 (.Load .Data))
    (unmasked : (transform_effective_address (.Virtaddr (pointer + immediate)) (.Load .Data)).run c.p.entry =
      .ok (.Virtaddr (pointer + immediate)) c.p.entry)
    (aligned : (pointer + immediate).toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (pointer + immediate) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 scope initial
  have unm := c.platform.transformLoad _ _ _ frame.1 unmasked
  have translation := c.platform.userMode _ _ _ frame.1 entryMode
  exact registerWordRead reg source unm status mode atStatus' mprv user translation ram aligned

private theorem readMappedByte (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate : Address)
    (scope : c.scope (pointer + immediate) 1 (.Load .Data))
    (initial : OrdinaryRead c.map c.p.entry (pointer + immediate) 1 (.Load .Data))
    (unmasked : (transform_effective_address (.Virtaddr (pointer + immediate)) (.Load .Data)).run c.p.entry =
      .ok (.Virtaddr (pointer + immediate)) c.p.entry)
    (aligned : (pointer + immediate).toNat % 1 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (pointer + immediate) 1)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 scope initial
  have unm := c.platform.transformLoad _ _ _ frame.1 unmasked
  have translation := c.platform.userMode _ _ _ frame.1 entryMode
  exact registerWidth1Read reg source unm status mode atStatus' mprv user translation ram aligned

private theorem writeMapped (c : Context) {s : RAMMachine} (value : Address)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x12 = some c.p.output)
    (source : (rX_bits (r 13)).run s = .ok value s) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (patchWord s c.physical value) := by
  have rp : (rX_bits (r 12)).run s = .ok c.p.output s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 _ pointer]
  have lease := c.wordPlatform.transport c.p.entry s _ _ frame c.writable
  have unm := lease.unmasked
  have writes := virtualWordWrite lease c.outputExtent.1 value
  have access : (vmem_write (r 12) 0 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s c.physical value) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok c.p.output s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ 13 0 value source access

private theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (reg : BitVec 5)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits (r 13)).run s = .ok lhs s)
    (right : (rX_bits (r reg)).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r reg) (r 13) .BLTU).run s =
      .ok (.Retire_Success ()) (if lhs.toNat < rhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs.toNat < rhs.toNat <;> simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]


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
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem combine_append (a b c : BitVec 8) :
    ((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) ||| c.zeroExtend 64 =
    ((a ++ b) ++ c).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  intro hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = ((a ++ b) ++ c)[_]
  all_goals rw [BitVec.getElem_append] <;> simp [BitVec.getElem_append]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b c : BitVec 8) : ((a ++ b) ++ c).zeroExtend 64 =
    BitVec.ofNat 64 (65536 * a.toNat + 256 * b.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64), BitVec.toNat_ofNat]
  change ((a ++ b) ++ c).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- The instruction arithmetic computes the pinned ETHLIB value. -/
theorem arithmetic_reference (a b c : BitVec 8) :
    ((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) ||| c.zeroExtend 64 =
      BitVec.ofNat 64 (Quic.Get24.reference (UInt8.ofBitVec a) (UInt8.ofBitVec b) (UInt8.ofBitVec c)) := by
  rw [combine_append, append_value, Quic.Get24.reference_eq]
  rfl


private theorem replayCase (c : Context) (enough : sufficient (available c) ∨ ¬ sufficient (available c)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 13 := by
  let s0 := c.p.entry
  have frame0 : ProtectedFrame c.footprint c.p.entry s0 := frame_refl _ _
  let staged0 := put s0 .nextPC ((relativeAddress c.p.base 0) + 2#64)
  let effect0 := put staged0 .x13 (available c)
  let s1 := put effect0 .PC (relativeAddress c.p.base 2)
  have stagedFrame0 : ProtectedFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have effectFrame0 : ProtectedFrame c.footprint c.p.entry effect0 :=
    frameSet c stagedFrame0 .x13 _ (by simp [ScratchRegister])
  have frame1 : ProtectedFrame c.footprint c.p.entry s1 :=
    frameSet c effectFrame0 .PC _ (by simp [ScratchRegister])
  have atPC0 : s0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [s0, relativeAddress] using c.pc
  have fetch0 : (fetch ()).run s0 = .ok (.F_RVC 0x6194) s0 := by
    rw [fetchAt c 0 (by decide) frame0 atPC0]
    simp only [highHalf, show 0 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have knownread0 : staged0.regs.get? .x11 = some c.p.count := by
    simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
  have read0 : (rX_bits (r 11)).run staged0 = .ok c.p.count staged0 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged0 .x11 _ knownread0]
  have execute0 : (executeSite (.C_LD (0, cr 3, cr 5))).run staged0 =
      .ok (.Retire_Success ()) effect0 := by
    apply loadCount
    simpa [available] using readMappedWord c (r 11) c.p.count 0
      (by simpa using c.countScope) (by simpa using c.countReadable)
      (by simpa using c.countUnmasked) (by simpa using c.countExtent.1) stagedFrame0 read0
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 2) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run s0 = .ok true s1 :=
    retire_compressed executeSite 0x6194 (.C_LD (0, cr 3, cr 5)) (relativeAddress c.p.base 0) (relativeAddress c.p.base 2) atPC0
      fetch0 (decode0 s0 (zca_of_frame frame0 c.misa)) execute0 next0
  have trace0 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s1 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 0), some (c.p.count, 8), none))
      (by simp only [observeAt, atPC0, bind, Option.bind]; rw [relativeDelta]; simp [staged0, s0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step0 k
  let staged2 := put s1 .nextPC ((relativeAddress c.p.base 2) + 2#64)
  let effect2 := put staged2 .x14 3
  let s2 := put effect2 .PC (relativeAddress c.p.base 4)
  have stagedFrame2 : ProtectedFrame c.footprint c.p.entry staged2 :=
    frameSet c frame1 .nextPC _ (by simp [ScratchRegister])
  have effectFrame2 : ProtectedFrame c.footprint c.p.entry effect2 :=
    frameSet c stagedFrame2 .x14 _ (by simp [ScratchRegister])
  have frame2 : ProtectedFrame c.footprint c.p.entry s2 :=
    frameSet c effectFrame2 .PC _ (by simp [ScratchRegister])
  have atPC2 : s1.regs.get? .PC = some (relativeAddress c.p.base 2) := by
    exact read_put _ .PC _
  have fetch2 : (fetch ()).run s1 = .ok (.F_RVC 0x470d) s1 := by
    rw [fetchAt c 2 (by decide) frame1 atPC2]
    simp only [highHalf, show 2 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute2 : (executeSite (.C_LI (3, r 14))).run staged2 =
      .ok (.Retire_Success ()) effect2 := by
    rfl
  have next2 : effect2.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeSite).run s1 = .ok true s2 :=
    retire_compressed executeSite 0x470d (.C_LI (3, r 14)) (relativeAddress c.p.base 2) (relativeAddress c.p.base 4) atPC2
      fetch2 (decode2 s1 (zca_of_frame frame1 c.misa)) execute2 next2
  have trace2 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s2 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 2), none, none))
      (by simp only [observeAt, atPC2, bind, Option.bind]; rw [relativeDelta]; simp [staged2, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step2 k
  rcases enough with enough | enough
  · let a := mappedBytes c.map c.p.input 1
    let b := mappedBytes c.map (c.p.input + 1) 1
    let d := mappedBytes c.map (c.p.input + 2) 1
    let high := (a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)
    let value := high ||| d.zeroExtend 64
    let staged4 := put s2 .nextPC ((relativeAddress c.p.base 4) + 4#64)
    let effect4 := staged4
    let s3 := put effect4 .PC (relativeAddress c.p.base 8)
    have stagedFrame4 : ProtectedFrame c.footprint c.p.entry staged4 :=
      frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
    have effectFrame4 : ProtectedFrame c.footprint c.p.entry effect4 :=
      stagedFrame4
    have frame3 : ProtectedFrame c.footprint c.p.entry s3 :=
      frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
    have atPC4 : s2.regs.get? .PC = some (relativeAddress c.p.base 4) := by
      exact read_put _ .PC _
    have fetch4 : (fetch ()).run s2 = .ok (.F_Base 0x00e6ef63) s2 := by
      rw [fetchAt c 4 (by decide) frame2 atPC4]
      simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownleft4 : staged4.regs.get? .x13 = some (available c) := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have left4 : (rX_bits (r 13)).run staged4 = .ok (available c) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x13 _ knownleft4]
    have knownright4 : staged4.regs.get? .x14 = some 3 := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right4 : (rX_bits (r 14)).run staged4 = .ok 3 staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ knownright4]
    have jump4 : (relativeAddress c.p.base 4) + sign_extend (m := 64) (30 : BitVec 13) = relativeAddress c.p.base 34 := by
      simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have align4 : Sail.BitVec.access ((relativeAddress c.p.base 4) + sign_extend (m := 64) (30 : BitVec 13)) 0 = 0#1 := by
      rw [jump4]
      exact c.codeAligned 34 (by decide)
    have execute4 : (executeSite (.BTYPE (30, r 14, r 13, .BLTU))).run staged4 =
        .ok (.Retire_Success ()) effect4 := by
      have known : staged4.regs.get? .PC = some (relativeAddress c.p.base 4) := by
        simpa only [staged4, read_put_other _ .nextPC .PC _ (by decide)] using atPC4
      have h := branchLT staged4 (relativeAddress c.p.base 4) 30 14 (available c) 3 known left4 right4
        align4 (zca_of_frame stagedFrame4 c.misa)
      have lt : ¬ (available c).toNat < (3 : Word).toNat := Nat.not_lt_of_ge enough
      rw [if_neg lt] at h
      exact h
    have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 8) := by
      simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step4 : (retireFetched executeSite).run s2 = .ok true s3 :=
      retire_base executeSite 0x00e6ef63 (.BTYPE (30, r 14, r 13, .BLTU)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 8) atPC4
        fetch4 (decode4 s2 (landingDisabled c frame2)) execute4 next4
    have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 4), none, none))
        (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step4 k
    let staged8 := put s3 .nextPC ((relativeAddress c.p.base 8) + 4#64)
    let effect8 := put staged8 .x13 (a.zeroExtend 64)
    let s4 := put effect8 .PC (relativeAddress c.p.base 12)
    have stagedFrame8 : ProtectedFrame c.footprint c.p.entry staged8 :=
      frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
    have effectFrame8 : ProtectedFrame c.footprint c.p.entry effect8 :=
      frameSet c stagedFrame8 .x13 _ (by simp [ScratchRegister])
    have frame4 : ProtectedFrame c.footprint c.p.entry s4 :=
      frameSet c effectFrame8 .PC _ (by simp [ScratchRegister])
    have atPC8 : s3.regs.get? .PC = some (relativeAddress c.p.base 8) := by
      exact read_put _ .PC _
    have fetch8 : (fetch ()).run s3 = .ok (.F_Base 0x00054683) s3 := by
      rw [fetchAt c 8 (by decide) frame3 atPC8]
      simp only [highHalf, show 8 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownread8 : staged8.regs.get? .x10 = some c.p.input := by
      simp [staged8, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have read8 : (rX_bits (r 10)).run staged8 = .ok c.p.input staged8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged8 .x10 _ knownread8]
    have execute8 : (executeSite (.LOAD (0, r 10, r 13, true, 1))).run staged8 =
        .ok (.Retire_Success ()) effect8 := by
      apply loadByte0
      simpa [relativeAddress, sign_extend, Sail.BitVec.signExtend, a, b, d] using readMappedByte c (r 10) c.p.input 0
        (by simpa [relativeAddress] using c.wireScope enough 0 (by decide))
        (by simpa [relativeAddress] using c.wireReadable enough 0 (by decide))
        (by simpa [relativeAddress] using c.wireUnmasked enough 0 (by decide))
        (by exact Nat.mod_one _) stagedFrame8 read8
    have next8 : effect8.regs.get? .nextPC = some (relativeAddress c.p.base 12) := by
      simp [effect8, staged8, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step8 : (retireFetched executeSite).run s3 = .ok true s4 :=
      retire_base executeSite 0x00054683 (.LOAD (0, r 10, r 13, true, 1)) (relativeAddress c.p.base 8) (relativeAddress c.p.base 12) atPC8
        fetch8 (decode8 s3 (landingDisabled c frame3)) execute8 next8
    have trace8 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 8), some (c.p.input, 1), none))
        (by simp only [observeAt, atPC8, bind, Option.bind]; rw [relativeDelta]; simp [staged8, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step8 k
    let staged12 := put s4 .nextPC ((relativeAddress c.p.base 12) + 4#64)
    let effect12 := put staged12 .x14 (b.zeroExtend 64)
    let s5 := put effect12 .PC (relativeAddress c.p.base 16)
    have stagedFrame12 : ProtectedFrame c.footprint c.p.entry staged12 :=
      frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
    have effectFrame12 : ProtectedFrame c.footprint c.p.entry effect12 :=
      frameSet c stagedFrame12 .x14 _ (by simp [ScratchRegister])
    have frame5 : ProtectedFrame c.footprint c.p.entry s5 :=
      frameSet c effectFrame12 .PC _ (by simp [ScratchRegister])
    have atPC12 : s4.regs.get? .PC = some (relativeAddress c.p.base 12) := by
      exact read_put _ .PC _
    have fetch12 : (fetch ()).run s4 = .ok (.F_Base 0x00154703) s4 := by
      rw [fetchAt c 12 (by decide) frame4 atPC12]
      simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownread12 : staged12.regs.get? .x10 = some c.p.input := by
      simp [staged12, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have read12 : (rX_bits (r 10)).run staged12 = .ok c.p.input staged12 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged12 .x10 _ knownread12]
    have execute12 : (executeSite (.LOAD (1, r 10, r 14, true, 1))).run staged12 =
        .ok (.Retire_Success ()) effect12 := by
      apply loadByte1
      simpa [relativeAddress, sign_extend, Sail.BitVec.signExtend, a, b, d] using readMappedByte c (r 10) c.p.input 1
        (by simpa [relativeAddress] using c.wireScope enough 1 (by decide))
        (by simpa [relativeAddress] using c.wireReadable enough 1 (by decide))
        (by simpa [relativeAddress] using c.wireUnmasked enough 1 (by decide))
        (by exact Nat.mod_one _) stagedFrame12 read12
    have next12 : effect12.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
      simp [effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step12 : (retireFetched executeSite).run s4 = .ok true s5 :=
      retire_base executeSite 0x00154703 (.LOAD (1, r 10, r 14, true, 1)) (relativeAddress c.p.base 12) (relativeAddress c.p.base 16) atPC12
        fetch12 (decode12 s4 (landingDisabled c frame4)) execute12 next12
    have trace12 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 12), some (c.p.input + 1, 1), none))
        (by simp only [observeAt, atPC12, bind, Option.bind]; rw [relativeDelta]; simp [staged12, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step12 k
    let staged16 := put s5 .nextPC ((relativeAddress c.p.base 16) + 4#64)
    let effect16 := put staged16 .x15 (d.zeroExtend 64)
    let s6 := put effect16 .PC (relativeAddress c.p.base 20)
    have stagedFrame16 : ProtectedFrame c.footprint c.p.entry staged16 :=
      frameSet c frame5 .nextPC _ (by simp [ScratchRegister])
    have effectFrame16 : ProtectedFrame c.footprint c.p.entry effect16 :=
      frameSet c stagedFrame16 .x15 _ (by simp [ScratchRegister])
    have frame6 : ProtectedFrame c.footprint c.p.entry s6 :=
      frameSet c effectFrame16 .PC _ (by simp [ScratchRegister])
    have atPC16 : s5.regs.get? .PC = some (relativeAddress c.p.base 16) := by
      exact read_put _ .PC _
    have fetch16 : (fetch ()).run s5 = .ok (.F_Base 0x00254783) s5 := by
      rw [fetchAt c 16 (by decide) frame5 atPC16]
      simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownread16 : staged16.regs.get? .x10 = some c.p.input := by
      simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have read16 : (rX_bits (r 10)).run staged16 = .ok c.p.input staged16 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged16 .x10 _ knownread16]
    have execute16 : (executeSite (.LOAD (2, r 10, r 15, true, 1))).run staged16 =
        .ok (.Retire_Success ()) effect16 := by
      apply loadByte2
      simpa [relativeAddress, sign_extend, Sail.BitVec.signExtend, a, b, d] using readMappedByte c (r 10) c.p.input 2
        (by simpa [relativeAddress] using c.wireScope enough 2 (by decide))
        (by simpa [relativeAddress] using c.wireReadable enough 2 (by decide))
        (by simpa [relativeAddress] using c.wireUnmasked enough 2 (by decide))
        (by exact Nat.mod_one _) stagedFrame16 read16
    have next16 : effect16.regs.get? .nextPC = some (relativeAddress c.p.base 20) := by
      simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step16 : (retireFetched executeSite).run s5 = .ok true s6 :=
      retire_base executeSite 0x00254783 (.LOAD (2, r 10, r 15, true, 1)) (relativeAddress c.p.base 16) (relativeAddress c.p.base 20) atPC16
        fetch16 (decode16 s5 (landingDisabled c frame5)) execute16 next16
    have trace16 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s6 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 16), some (c.p.input + 2, 1), none))
        (by simp only [observeAt, atPC16, bind, Option.bind]; rw [relativeDelta]; simp [staged16, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step16 k
    let staged20 := put s6 .nextPC ((relativeAddress c.p.base 20) + 2#64)
    let effect20 := put staged20 .x13 (a.zeroExtend 64 <<< 16)
    let s7 := put effect20 .PC (relativeAddress c.p.base 22)
    have stagedFrame20 : ProtectedFrame c.footprint c.p.entry staged20 :=
      frameSet c frame6 .nextPC _ (by simp [ScratchRegister])
    have effectFrame20 : ProtectedFrame c.footprint c.p.entry effect20 :=
      frameSet c stagedFrame20 .x13 _ (by simp [ScratchRegister])
    have frame7 : ProtectedFrame c.footprint c.p.entry s7 :=
      frameSet c effectFrame20 .PC _ (by simp [ScratchRegister])
    have atPC20 : s6.regs.get? .PC = some (relativeAddress c.p.base 20) := by
      exact read_put _ .PC _
    have fetch20 : (fetch ()).run s6 = .ok (.F_RVC 0x06c2) s6 := by
      rw [fetchAt c 20 (by decide) frame6 atPC20]
      simp only [highHalf, show 20 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have known20 : staged20.regs.get? .x13 = some (a.zeroExtend 64) := by
      simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute20 : (executeSite (.C_SLLI (16, r 13))).run staged20 =
        .ok (.Retire_Success ()) effect20 := by
      exact execute_shift16 staged20 (a.zeroExtend 64) known20
    have next20 : effect20.regs.get? .nextPC = some (relativeAddress c.p.base 22) := by
      simp [effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step20 : (retireFetched executeSite).run s6 = .ok true s7 :=
      retire_compressed executeSite 0x06c2 (.C_SLLI (16, r 13)) (relativeAddress c.p.base 20) (relativeAddress c.p.base 22) atPC20
        fetch20 (decode20 s6 (zca_of_frame frame6 c.misa)) execute20 next20
    have trace20 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s7 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 20), none, none))
        (by simp only [observeAt, atPC20, bind, Option.bind]; rw [relativeDelta]; simp [staged20, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step20 k
    let staged22 := put s7 .nextPC ((relativeAddress c.p.base 22) + 2#64)
    let effect22 := put staged22 .x14 (b.zeroExtend 64 <<< 8)
    let s8 := put effect22 .PC (relativeAddress c.p.base 24)
    have stagedFrame22 : ProtectedFrame c.footprint c.p.entry staged22 :=
      frameSet c frame7 .nextPC _ (by simp [ScratchRegister])
    have effectFrame22 : ProtectedFrame c.footprint c.p.entry effect22 :=
      frameSet c stagedFrame22 .x14 _ (by simp [ScratchRegister])
    have frame8 : ProtectedFrame c.footprint c.p.entry s8 :=
      frameSet c effectFrame22 .PC _ (by simp [ScratchRegister])
    have atPC22 : s7.regs.get? .PC = some (relativeAddress c.p.base 22) := by
      exact read_put _ .PC _
    have fetch22 : (fetch ()).run s7 = .ok (.F_RVC 0x0722) s7 := by
      rw [fetchAt c 22 (by decide) frame7 atPC22]
      simp only [highHalf, show 22 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have known22 : staged22.regs.get? .x14 = some (b.zeroExtend 64) := by
      simp [staged22, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute22 : (executeSite (.C_SLLI (8, r 14))).run staged22 =
        .ok (.Retire_Success ()) effect22 := by
      exact execute_shift8 staged22 (b.zeroExtend 64) known22
    have next22 : effect22.regs.get? .nextPC = some (relativeAddress c.p.base 24) := by
      simp [effect22, staged22, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step22 : (retireFetched executeSite).run s7 = .ok true s8 :=
      retire_compressed executeSite 0x0722 (.C_SLLI (8, r 14)) (relativeAddress c.p.base 22) (relativeAddress c.p.base 24) atPC22
        fetch22 (decode22 s7 (zca_of_frame frame7 c.misa)) execute22 next22
    have trace22 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s8 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 22), none, none))
        (by simp only [observeAt, atPC22, bind, Option.bind]; rw [relativeDelta]; simp [staged22, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step22 k
    let staged24 := put s8 .nextPC ((relativeAddress c.p.base 24) + 2#64)
    let effect24 := put staged24 .x13 high
    let s9 := put effect24 .PC (relativeAddress c.p.base 26)
    have stagedFrame24 : ProtectedFrame c.footprint c.p.entry staged24 :=
      frameSet c frame8 .nextPC _ (by simp [ScratchRegister])
    have effectFrame24 : ProtectedFrame c.footprint c.p.entry effect24 :=
      frameSet c stagedFrame24 .x13 _ (by simp [ScratchRegister])
    have frame9 : ProtectedFrame c.footprint c.p.entry s9 :=
      frameSet c effectFrame24 .PC _ (by simp [ScratchRegister])
    have atPC24 : s8.regs.get? .PC = some (relativeAddress c.p.base 24) := by
      exact read_put _ .PC _
    have fetch24 : (fetch ()).run s8 = .ok (.F_RVC 0x8ed9) s8 := by
      rw [fetchAt c 24 (by decide) frame8 atPC24]
      simp only [highHalf, show 24 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have left24 : staged24.regs.get? .x13 = some (a.zeroExtend 64 <<< 16) := by
      simp [staged24, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right24 : staged24.regs.get? .x14 = some (b.zeroExtend 64 <<< 8) := by
      simp [staged24, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute24 : (executeSite (.C_OR (cr 5, cr 6))).run staged24 =
        .ok (.Retire_Success ()) effect24 := by
      exact execute_or6 staged24 (a.zeroExtend 64 <<< 16) (b.zeroExtend 64 <<< 8) left24 right24
    have next24 : effect24.regs.get? .nextPC = some (relativeAddress c.p.base 26) := by
      simp [effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step24 : (retireFetched executeSite).run s8 = .ok true s9 :=
      retire_compressed executeSite 0x8ed9 (.C_OR (cr 5, cr 6)) (relativeAddress c.p.base 24) (relativeAddress c.p.base 26) atPC24
        fetch24 (decode24 s8 (zca_of_frame frame8 c.misa)) execute24 next24
    have trace24 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s9 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 24), none, none))
        (by simp only [observeAt, atPC24, bind, Option.bind]; rw [relativeDelta]; simp [staged24, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step24 k
    let staged26 := put s9 .nextPC ((relativeAddress c.p.base 26) + 2#64)
    let effect26 := put staged26 .x13 value
    let s10 := put effect26 .PC (relativeAddress c.p.base 28)
    have stagedFrame26 : ProtectedFrame c.footprint c.p.entry staged26 :=
      frameSet c frame9 .nextPC _ (by simp [ScratchRegister])
    have effectFrame26 : ProtectedFrame c.footprint c.p.entry effect26 :=
      frameSet c stagedFrame26 .x13 _ (by simp [ScratchRegister])
    have frame10 : ProtectedFrame c.footprint c.p.entry s10 :=
      frameSet c effectFrame26 .PC _ (by simp [ScratchRegister])
    have atPC26 : s9.regs.get? .PC = some (relativeAddress c.p.base 26) := by
      exact read_put _ .PC _
    have fetch26 : (fetch ()).run s9 = .ok (.F_RVC 0x8edd) s9 := by
      rw [fetchAt c 26 (by decide) frame9 atPC26]
      simp only [highHalf, show 26 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have left26 : staged26.regs.get? .x13 = some high := by
      simp [staged26, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right26 : staged26.regs.get? .x15 = some (d.zeroExtend 64) := by
      simp [staged26, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute26 : (executeSite (.C_OR (cr 5, cr 7))).run staged26 =
        .ok (.Retire_Success ()) effect26 := by
      exact execute_or7 staged26 high (d.zeroExtend 64) left26 right26
    have next26 : effect26.regs.get? .nextPC = some (relativeAddress c.p.base 28) := by
      simp [effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step26 : (retireFetched executeSite).run s9 = .ok true s10 :=
      retire_compressed executeSite 0x8edd (.C_OR (cr 5, cr 7)) (relativeAddress c.p.base 26) (relativeAddress c.p.base 28) atPC26
        fetch26 (decode26 s9 (zca_of_frame frame9 c.misa)) execute26 next26
    have trace26 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s10 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 26), none, none))
        (by simp only [observeAt, atPC26, bind, Option.bind]; rw [relativeDelta]; simp [staged26, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step26 k
    let staged28 := put s10 .nextPC ((relativeAddress c.p.base 28) + 2#64)
    let effect28 := patchWord staged28 c.physical value
    let s11 := put effect28 .PC (relativeAddress c.p.base 30)
    have stagedFrame28 : ProtectedFrame c.footprint c.p.entry staged28 :=
      frameSet c frame10 .nextPC _ (by simp [ScratchRegister])
    have effectFrame28 : ProtectedFrame c.footprint c.p.entry effect28 :=
      frame_trans stagedFrame28 (frame_patchWord _ _ _ _ c.physicalSeparate)
    have frame11 : ProtectedFrame c.footprint c.p.entry s11 :=
      frameSet c effectFrame28 .PC _ (by simp [ScratchRegister])
    have atPC28 : s10.regs.get? .PC = some (relativeAddress c.p.base 28) := by
      exact read_put _ .PC _
    have fetch28 : (fetch ()).run s10 = .ok (.F_RVC 0xe214) s10 := by
      rw [fetchAt c 28 (by decide) frame10 atPC28]
      simp only [highHalf, show 28 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have out28 : staged28.regs.get? .x12 = some c.p.output := by
      simp [staged28, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have knownread28 : staged28.regs.get? .x13 = some value := by
      simp [staged28, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have read28 : (rX_bits (r 13)).run staged28 = .ok value staged28 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged28 .x13 _ knownread28]
    have execute28 : (executeSite (.C_SD (0, cr 4, cr 5))).run staged28 =
        .ok (.Retire_Success ()) effect28 := by
      exact writeMapped c value stagedFrame28 out28 read28
    have next28 : effect28.regs.get? .nextPC = some (relativeAddress c.p.base 30) := by
      simp [effect28, staged28, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step28 : (retireFetched executeSite).run s10 = .ok true s11 :=
      retire_compressed executeSite 0xe214 (.C_SD (0, cr 4, cr 5)) (relativeAddress c.p.base 28) (relativeAddress c.p.base 30) atPC28
        fetch28 (decode28 s10 (zca_of_frame frame10 c.misa)) execute28 next28
    have trace28 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s11 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 28), none, some (c.p.output, 8)))
        (by simp only [observeAt, atPC28, bind, Option.bind]; rw [relativeDelta]; simp [staged28, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step28 k
    let staged30 := put s11 .nextPC ((relativeAddress c.p.base 30) + 2#64)
    let effect30 := put staged30 .x10 0
    let s12 := put effect30 .PC (relativeAddress c.p.base 32)
    have stagedFrame30 : ProtectedFrame c.footprint c.p.entry staged30 :=
      frameSet c frame11 .nextPC _ (by simp [ScratchRegister])
    have effectFrame30 : ProtectedFrame c.footprint c.p.entry effect30 :=
      frameSet c stagedFrame30 .x10 _ (by simp [ScratchRegister])
    have frame12 : ProtectedFrame c.footprint c.p.entry s12 :=
      frameSet c effectFrame30 .PC _ (by simp [ScratchRegister])
    have atPC30 : s11.regs.get? .PC = some (relativeAddress c.p.base 30) := by
      exact read_put _ .PC _
    have fetch30 : (fetch ()).run s11 = .ok (.F_RVC 0x4501) s11 := by
      rw [fetchAt c 30 (by decide) frame11 atPC30]
      simp only [highHalf, show 30 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have execute30 : (executeSite (.C_LI (0, r 10))).run staged30 =
        .ok (.Retire_Success ()) effect30 := by
      rfl
    have next30 : effect30.regs.get? .nextPC = some (relativeAddress c.p.base 32) := by
      simp [effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step30 : (retireFetched executeSite).run s11 = .ok true s12 :=
      retire_compressed executeSite 0x4501 (.C_LI (0, r 10)) (relativeAddress c.p.base 30) (relativeAddress c.p.base 32) atPC30
        fetch30 (decode30 s11 (zca_of_frame frame11 c.misa)) execute30 next30
    have trace30 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s12 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 30), none, none))
        (by simp only [observeAt, atPC30, bind, Option.bind]; rw [relativeDelta]; simp [staged30, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, effect28, staged28, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step30 k
    let staged32 := put s12 .nextPC ((relativeAddress c.p.base 32) + 2#64)
    let effect32 := put staged32 .nextPC (c.p.target)
    let s13 := put effect32 .PC (c.p.target)
    have stagedFrame32 : ProtectedFrame c.footprint c.p.entry staged32 :=
      frameSet c frame12 .nextPC _ (by simp [ScratchRegister])
    have effectFrame32 : ProtectedFrame c.footprint c.p.entry effect32 :=
      frameSet c stagedFrame32 .nextPC _ (by simp [ScratchRegister])
    have frame13 : ProtectedFrame c.footprint c.p.entry s13 :=
      frameSet c effectFrame32 .PC _ (by simp [ScratchRegister])
    have atPC32 : s12.regs.get? .PC = some (relativeAddress c.p.base 32) := by
      exact read_put _ .PC _
    have fetch32 : (fetch ()).run s12 = .ok (.F_RVC 0x8082) s12 := by
      rw [fetchAt c 32 (by decide) frame12 atPC32]
      simp only [highHalf, show 32 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have return32 : staged32.regs.get? .x1 = some c.p.target := by
      simp [staged32, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, effect28, staged28, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute32 : (executeSite (.C_JR (r 1))).run staged32 =
        .ok (.Retire_Success ()) effect32 := by
      exact run_link_return staged32 c.p.target _ return32 (read_put _ .nextPC _)
        c.target (zca_of_frame stagedFrame32 c.misa) (landingDisabled c stagedFrame32)
    have next32 : effect32.regs.get? .nextPC = some (c.p.target) := by
      simp [effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step32 : (retireFetched executeSite).run s12 = .ok true s13 :=
      retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 32) (c.p.target) atPC32
        fetch32 (decode32 s12 (zca_of_frame frame12 c.misa)) execute32 next32
    have trace32 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s13 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 32), none, none))
        (by simp only [observeAt, atPC32, bind, Option.bind]; rw [relativeDelta]; simp [staged32, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, effect28, staged28, effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step32 k
    refine ⟨s13, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simpa only [expectedTrace, enough, if_pos, List.cons_append, List.nil_append] using
        trace0 (trace2 (trace4 (trace8 (trace12 (trace16 (trace20 (trace22 (trace24 (trace26 (trace28 (trace30 (trace32 (Fetched.done s13)))))))))))))
    · have same := arithmetic_reference a b d
      have memory : s13.mem = (patchWord (put s10 .nextPC (relativeAddress c.p.base 28 + 2)) c.physical value).mem := rfl
      rw [memory, patchMemCongr c.physical value (show (put s10 .nextPC (relativeAddress c.p.base 28 + 2)).mem = c.p.entry.mem from rfl)]
      simp [referenceMemory, writeReference, decodeField, reference, enough, value, high, a, b, d, same]
    · refine ⟨read_put _ .PC _, ?_, ?_⟩
      · simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, effect28, staged28, effect30, staged30, effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, statusWord, reference, status, enough]
      · intro reg hp hn ha hd he hf
        simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect16, staged16, effect20, staged20, effect22, staged22, effect24, staged24, effect26, staged26, effect28, staged28, effect30, staged30, effect32, staged32, patchRegs,
          read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x10 reg _ ha, read_put_other _ .x13 reg _ hd,
          read_put_other _ .x14 reg _ he, read_put_other _ .x15 reg _ hf]
  · let staged4 := put s2 .nextPC ((relativeAddress c.p.base 4) + 4#64)
    let effect4 := put staged4 .nextPC (relativeAddress c.p.base 34)
    let s3 := put effect4 .PC (relativeAddress c.p.base 34)
    have stagedFrame4 : ProtectedFrame c.footprint c.p.entry staged4 :=
      frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
    have effectFrame4 : ProtectedFrame c.footprint c.p.entry effect4 :=
      frameSet c stagedFrame4 .nextPC _ (by simp [ScratchRegister])
    have frame3 : ProtectedFrame c.footprint c.p.entry s3 :=
      frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
    have atPC4 : s2.regs.get? .PC = some (relativeAddress c.p.base 4) := by
      exact read_put _ .PC _
    have fetch4 : (fetch ()).run s2 = .ok (.F_Base 0x00e6ef63) s2 := by
      rw [fetchAt c 4 (by decide) frame2 atPC4]
      simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownleft4 : staged4.regs.get? .x13 = some (available c) := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have left4 : (rX_bits (r 13)).run staged4 = .ok (available c) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x13 _ knownleft4]
    have knownright4 : staged4.regs.get? .x14 = some 3 := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right4 : (rX_bits (r 14)).run staged4 = .ok 3 staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ knownright4]
    have jump4 : (relativeAddress c.p.base 4) + sign_extend (m := 64) (30 : BitVec 13) = relativeAddress c.p.base 34 := by
      simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have align4 : Sail.BitVec.access ((relativeAddress c.p.base 4) + sign_extend (m := 64) (30 : BitVec 13)) 0 = 0#1 := by
      rw [jump4]
      exact c.codeAligned 34 (by decide)
    have execute4 : (executeSite (.BTYPE (30, r 14, r 13, .BLTU))).run staged4 =
        .ok (.Retire_Success ()) effect4 := by
      have known : staged4.regs.get? .PC = some (relativeAddress c.p.base 4) := by
        simpa only [staged4, read_put_other _ .nextPC .PC _ (by decide)] using atPC4
      have h := branchLT staged4 (relativeAddress c.p.base 4) 30 14 (available c) 3 known left4 right4
        align4 (zca_of_frame stagedFrame4 c.misa)
      have lt : (available c).toNat < (3 : Word).toNat := Nat.lt_of_not_ge enough
      rw [if_pos lt, jump4] at h
      exact h
    have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 34) := by
      simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step4 : (retireFetched executeSite).run s2 = .ok true s3 :=
      retire_base executeSite 0x00e6ef63 (.BTYPE (30, r 14, r 13, .BLTU)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 34) atPC4
        fetch4 (decode4 s2 (landingDisabled c frame2)) execute4 next4
    have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 4), none, none))
        (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step4 k
    let staged34 := put s3 .nextPC ((relativeAddress c.p.base 34) + 2#64)
    let effect34 := put staged34 .x10 2
    let s4 := put effect34 .PC (relativeAddress c.p.base 36)
    have stagedFrame34 : ProtectedFrame c.footprint c.p.entry staged34 :=
      frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
    have effectFrame34 : ProtectedFrame c.footprint c.p.entry effect34 :=
      frameSet c stagedFrame34 .x10 _ (by simp [ScratchRegister])
    have frame4 : ProtectedFrame c.footprint c.p.entry s4 :=
      frameSet c effectFrame34 .PC _ (by simp [ScratchRegister])
    have atPC34 : s3.regs.get? .PC = some (relativeAddress c.p.base 34) := by
      exact read_put _ .PC _
    have fetch34 : (fetch ()).run s3 = .ok (.F_RVC 0x4509) s3 := by
      rw [fetchAt c 34 (by decide) frame3 atPC34]
      simp only [highHalf, show 34 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have execute34 : (executeSite (.C_LI (2, r 10))).run staged34 =
        .ok (.Retire_Success ()) effect34 := by
      rfl
    have next34 : effect34.regs.get? .nextPC = some (relativeAddress c.p.base 36) := by
      simp [effect34, staged34, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step34 : (retireFetched executeSite).run s3 = .ok true s4 :=
      retire_compressed executeSite 0x4509 (.C_LI (2, r 10)) (relativeAddress c.p.base 34) (relativeAddress c.p.base 36) atPC34
        fetch34 (decode34 s3 (zca_of_frame frame3 c.misa)) execute34 next34
    have trace34 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 34), none, none))
        (by simp only [observeAt, atPC34, bind, Option.bind]; rw [relativeDelta]; simp [staged34, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step34 k
    let staged36 := put s4 .nextPC ((relativeAddress c.p.base 36) + 2#64)
    let effect36 := put staged36 .nextPC (c.p.target)
    let s5 := put effect36 .PC (c.p.target)
    have stagedFrame36 : ProtectedFrame c.footprint c.p.entry staged36 :=
      frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
    have effectFrame36 : ProtectedFrame c.footprint c.p.entry effect36 :=
      frameSet c stagedFrame36 .nextPC _ (by simp [ScratchRegister])
    have frame5 : ProtectedFrame c.footprint c.p.entry s5 :=
      frameSet c effectFrame36 .PC _ (by simp [ScratchRegister])
    have atPC36 : s4.regs.get? .PC = some (relativeAddress c.p.base 36) := by
      exact read_put _ .PC _
    have fetch36 : (fetch ()).run s4 = .ok (.F_RVC 0x8082) s4 := by
      rw [fetchAt c 36 (by decide) frame4 atPC36]
      rfl
    have return36 : staged36.regs.get? .x1 = some c.p.target := by
      simp [staged36, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect34, staged34, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute36 : (executeSite (.C_JR (r 1))).run staged36 =
        .ok (.Retire_Success ()) effect36 := by
      exact run_link_return staged36 c.p.target _ return36 (read_put _ .nextPC _)
        c.target (zca_of_frame stagedFrame36 c.misa) (landingDisabled c stagedFrame36)
    have next36 : effect36.regs.get? .nextPC = some (c.p.target) := by
      simp [effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step36 : (retireFetched executeSite).run s4 = .ok true s5 :=
      retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 36) (c.p.target) atPC36
        fetch36 (decode36 s4 (zca_of_frame frame4 c.misa)) execute36 next36
    have trace36 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 36), none, none))
        (by simp only [observeAt, atPC36, bind, Option.bind]; rw [relativeDelta]; simp [staged36, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect34, staged34, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step36 k
    refine ⟨s5, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simpa only [expectedTrace, enough, if_neg, List.cons_append, List.nil_append] using
        trace0 (trace2 (trace4 (trace34 (trace36 (Fetched.done s5)))))
    · simp [referenceMemory, writeReference, decodeField, reference, enough]
      rfl
    · refine ⟨read_put _ .PC _, ?_, ?_⟩
      · simp [s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect34, staged34, effect36, staged36, patchRegs, put, Std.ExtDHashMap.get?_insert, statusWord, reference, status, enough]
      · intro reg hp hn ha hd he hf
        simp only [s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect34, staged34, effect36, staged36, patchRegs,
          read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x10 reg _ ha, read_put_other _ .x13 reg _ hd,
          read_put_other _ .x14 reg _ he, read_put_other _ .x15 reg _ hf]

private theorem replay : Contract := by
  intro c
  exact replayCase c (Classical.em _)

theorem quic_rd24.equal : Expected := by
  exact ⟨replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay⟩

end Quic.Rd24.RISCV64

#print axioms Quic.Rd24.RISCV64.quic_rd24.equal
