import Proofs.RISCV64RegisterPresence
import Requirements.QuicRd8RISCV64
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Rd8.RISCV64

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
    (encdec_compressed_backwards 0x4705).run s = .ok (.C_LI (1, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e6e763).run s = .ok (.BTYPE (14, r 14, r 13, .BLTU)) s := by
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
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe214).run s = .ok (.C_SD (0, cr 4, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode14 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4509).run s = .ok (.C_LI (2, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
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

private theorem value_eq (byte : BitVec 8) :
    byte.zeroExtend 64 = BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE [UInt8.ofBitVec byte]) := by
  apply BitVec.eq_of_toNat_eq
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]

theorem replayCase (c : Context) (enough : sufficient (available c) ∨ ¬ sufficient (available c)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 7 ∧ RetainsRegs c.p.entry t := by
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
  let effect2 := put staged2 .x14 1
  let s2 := put effect2 .PC (relativeAddress c.p.base 4)
  have stagedFrame2 : ProtectedFrame c.footprint c.p.entry staged2 :=
    frameSet c frame1 .nextPC _ (by simp [ScratchRegister])
  have effectFrame2 : ProtectedFrame c.footprint c.p.entry effect2 :=
    frameSet c stagedFrame2 .x14 _ (by simp [ScratchRegister])
  have frame2 : ProtectedFrame c.footprint c.p.entry s2 :=
    frameSet c effectFrame2 .PC _ (by simp [ScratchRegister])
  have atPC2 : s1.regs.get? .PC = some (relativeAddress c.p.base 2) := by
    exact read_put _ .PC _
  have fetch2 : (fetch ()).run s1 = .ok (.F_RVC 0x4705) s1 := by
    rw [fetchAt c 2 (by decide) frame1 atPC2]
    simp only [highHalf, show 2 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
  have execute2 : (executeSite (.C_LI (1, r 14))).run staged2 =
      .ok (.Retire_Success ()) effect2 := by
    rfl
  have next2 : effect2.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeSite).run s1 = .ok true s2 :=
    retire_compressed executeSite 0x4705 (.C_LI (1, r 14)) (relativeAddress c.p.base 2) (relativeAddress c.p.base 4) atPC2
      fetch2 (decode2 s1 (zca_of_frame frame1 c.misa)) execute2 next2
  have trace2 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s2 tail t) :=
    Fetched.next (head := ((relativeAddress c.p.base 2), none, none))
      (by simp only [observeAt, atPC2, bind, Option.bind]; rw [relativeDelta]; simp [staged2, s1, s0, effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step2 k
  rcases enough with enough | enough
  · let a := mappedBytes c.map c.p.input 1
    let value := a.zeroExtend 64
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
    have fetch4 : (fetch ()).run s2 = .ok (.F_Base 0x00e6e763) s2 := by
      rw [fetchAt c 4 (by decide) frame2 atPC4]
      simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownleft4 : staged4.regs.get? .x13 = some (available c) := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have left4 : (rX_bits (r 13)).run staged4 = .ok (available c) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x13 _ knownleft4]
    have knownright4 : staged4.regs.get? .x14 = some 1 := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right4 : (rX_bits (r 14)).run staged4 = .ok 1 staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ knownright4]
    have jump4 : (relativeAddress c.p.base 4) + sign_extend (m := 64) (14 : BitVec 13) = relativeAddress c.p.base 18 := by
      simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have align4 : Sail.BitVec.access ((relativeAddress c.p.base 4) + sign_extend (m := 64) (14 : BitVec 13)) 0 = 0#1 := by
      rw [jump4]
      exact c.codeAligned 18 (by decide)
    have execute4 : (executeSite (.BTYPE (14, r 14, r 13, .BLTU))).run staged4 =
        .ok (.Retire_Success ()) effect4 := by
      have known : staged4.regs.get? .PC = some (relativeAddress c.p.base 4) := by
        simpa only [staged4, read_put_other _ .nextPC .PC _ (by decide)] using atPC4
      have h := branchLT staged4 (relativeAddress c.p.base 4) 14 14 (available c) 1 known left4 right4
        align4 (zca_of_frame stagedFrame4 c.misa)
      have lt : ¬ (available c).toNat < (1 : Word).toNat := Nat.not_lt_of_ge enough
      rw [if_neg lt] at h
      exact h
    have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 8) := by
      simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step4 : (retireFetched executeSite).run s2 = .ok true s3 :=
      retire_base executeSite 0x00e6e763 (.BTYPE (14, r 14, r 13, .BLTU)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 8) atPC4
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
      simpa [relativeAddress, sign_extend, Sail.BitVec.signExtend, a] using readMappedByte c (r 10) c.p.input 0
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
    let staged12 := put s4 .nextPC ((relativeAddress c.p.base 12) + 2#64)
    let effect12 := patchWord staged12 c.physical value
    let s5 := put effect12 .PC (relativeAddress c.p.base 14)
    have stagedFrame12 : ProtectedFrame c.footprint c.p.entry staged12 :=
      frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
    have effectFrame12 : ProtectedFrame c.footprint c.p.entry effect12 :=
      frame_trans stagedFrame12 (frame_patchWord _ _ _ _ c.physicalSeparate)
    have frame5 : ProtectedFrame c.footprint c.p.entry s5 :=
      frameSet c effectFrame12 .PC _ (by simp [ScratchRegister])
    have atPC12 : s4.regs.get? .PC = some (relativeAddress c.p.base 12) := by
      exact read_put _ .PC _
    have fetch12 : (fetch ()).run s4 = .ok (.F_RVC 0xe214) s4 := by
      rw [fetchAt c 12 (by decide) frame4 atPC12]
      simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have out12 : staged12.regs.get? .x12 = some c.p.output := by
      simp [staged12, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, value, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have knownread12 : staged12.regs.get? .x13 = some value := by
      simp [staged12, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, value, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have read12 : (rX_bits (r 13)).run staged12 = .ok value staged12 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged12 .x13 _ knownread12]
    have execute12 : (executeSite (.C_SD (0, cr 4, cr 5))).run staged12 =
        .ok (.Retire_Success ()) effect12 := by
      exact writeMapped c value stagedFrame12 out12 read12
    have next12 : effect12.regs.get? .nextPC = some (relativeAddress c.p.base 14) := by
      simp [effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step12 : (retireFetched executeSite).run s4 = .ok true s5 :=
      retire_compressed executeSite 0xe214 (.C_SD (0, cr 4, cr 5)) (relativeAddress c.p.base 12) (relativeAddress c.p.base 14) atPC12
        fetch12 (decode12 s4 (zca_of_frame frame4 c.misa)) execute12 next12
    have trace12 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 12), none, some (c.p.output, 8)))
        (by simp only [observeAt, atPC12, bind, Option.bind]; rw [relativeDelta]; simp [staged12, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, value, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step12 k
    let staged14 := put s5 .nextPC ((relativeAddress c.p.base 14) + 2#64)
    let effect14 := put staged14 .x10 0
    let s6 := put effect14 .PC (relativeAddress c.p.base 16)
    have stagedFrame14 : ProtectedFrame c.footprint c.p.entry staged14 :=
      frameSet c frame5 .nextPC _ (by simp [ScratchRegister])
    have effectFrame14 : ProtectedFrame c.footprint c.p.entry effect14 :=
      frameSet c stagedFrame14 .x10 _ (by simp [ScratchRegister])
    have frame6 : ProtectedFrame c.footprint c.p.entry s6 :=
      frameSet c effectFrame14 .PC _ (by simp [ScratchRegister])
    have atPC14 : s5.regs.get? .PC = some (relativeAddress c.p.base 14) := by
      exact read_put _ .PC _
    have fetch14 : (fetch ()).run s5 = .ok (.F_RVC 0x4501) s5 := by
      rw [fetchAt c 14 (by decide) frame5 atPC14]
      simp only [highHalf, show 14 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have execute14 : (executeSite (.C_LI (0, r 10))).run staged14 =
        .ok (.Retire_Success ()) effect14 := by
      rfl
    have next14 : effect14.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
      simp [effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step14 : (retireFetched executeSite).run s5 = .ok true s6 :=
      retire_compressed executeSite 0x4501 (.C_LI (0, r 10)) (relativeAddress c.p.base 14) (relativeAddress c.p.base 16) atPC14
        fetch14 (decode14 s5 (zca_of_frame frame5 c.misa)) execute14 next14
    have trace14 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s6 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 14), none, none))
        (by simp only [observeAt, atPC14, bind, Option.bind]; rw [relativeDelta]; simp [staged14, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step14 k
    let staged16 := put s6 .nextPC ((relativeAddress c.p.base 16) + 2#64)
    let effect16 := put staged16 .nextPC (c.p.target)
    let s7 := put effect16 .PC (c.p.target)
    have stagedFrame16 : ProtectedFrame c.footprint c.p.entry staged16 :=
      frameSet c frame6 .nextPC _ (by simp [ScratchRegister])
    have effectFrame16 : ProtectedFrame c.footprint c.p.entry effect16 :=
      frameSet c stagedFrame16 .nextPC _ (by simp [ScratchRegister])
    have frame7 : ProtectedFrame c.footprint c.p.entry s7 :=
      frameSet c effectFrame16 .PC _ (by simp [ScratchRegister])
    have atPC16 : s6.regs.get? .PC = some (relativeAddress c.p.base 16) := by
      exact read_put _ .PC _
    have fetch16 : (fetch ()).run s6 = .ok (.F_RVC 0x8082) s6 := by
      rw [fetchAt c 16 (by decide) frame6 atPC16]
      simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have return16 : staged16.regs.get? .x1 = some c.p.target := by
      simp [staged16, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute16 : (executeSite (.C_JR (r 1))).run staged16 =
        .ok (.Retire_Success ()) effect16 := by
      exact run_link_return staged16 c.p.target _ return16 (read_put _ .nextPC _)
        c.target (zca_of_frame stagedFrame16 c.misa) (landingDisabled c stagedFrame16)
    have next16 : effect16.regs.get? .nextPC = some (c.p.target) := by
      simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step16 : (retireFetched executeSite).run s6 = .ok true s7 :=
      retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 16) (c.p.target) atPC16
        fetch16 (decode16 s6 (zca_of_frame frame6 c.misa)) execute16 next16
    have trace16 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s7 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 16), none, none))
        (by simp only [observeAt, atPC16, bind, Option.bind]; rw [relativeDelta]; simp [staged16, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect14, staged14, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step16 k
    refine ⟨s7, ?_, ?_, ?_, by simp [expectedTrace, enough], ?_⟩
    · simpa only [expectedTrace, enough, if_pos, List.cons_append, List.nil_append] using
        trace0 (trace2 (trace4 (trace8 (trace12 (trace14 (trace16 (Fetched.done s7)))))))
    · have same := value_eq a
      have memory : s7.mem = (patchWord (put s4 .nextPC (relativeAddress c.p.base 12 + 2)) c.physical value).mem := rfl
      rw [memory, patchMemCongr c.physical value (show (put s4 .nextPC (relativeAddress c.p.base 12 + 2)).mem = c.p.entry.mem from rfl)]
      simp [referenceMemory, writeReference, decodeField, reference, enough, value, a, same]
    · refine ⟨read_put _ .PC _, ?_, ?_⟩
      · simp [s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect14, staged14, effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, statusWord, reference, status, enough]
      · intro reg hp hn ha hd he
        simp only [s7, s6, s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect8, staged8, effect12, staged12, effect14, staged14, effect16, staged16, patchRegs,
          read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x10 reg _ ha, read_put_other _ .x13 reg _ hd,
          read_put_other _ .x14 reg _ he]
    · iterate 7 apply RetainsRegs.set
      apply RetainsRegs.wordStore
      iterate 12 apply RetainsRegs.set
      exact RetainsRegs.refl _
  · let staged4 := put s2 .nextPC ((relativeAddress c.p.base 4) + 4#64)
    let effect4 := put staged4 .nextPC (relativeAddress c.p.base 18)
    let s3 := put effect4 .PC (relativeAddress c.p.base 18)
    have stagedFrame4 : ProtectedFrame c.footprint c.p.entry staged4 :=
      frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
    have effectFrame4 : ProtectedFrame c.footprint c.p.entry effect4 :=
      frameSet c stagedFrame4 .nextPC _ (by simp [ScratchRegister])
    have frame3 : ProtectedFrame c.footprint c.p.entry s3 :=
      frameSet c effectFrame4 .PC _ (by simp [ScratchRegister])
    have atPC4 : s2.regs.get? .PC = some (relativeAddress c.p.base 4) := by
      exact read_put _ .PC _
    have fetch4 : (fetch ()).run s2 = .ok (.F_Base 0x00e6e763) s2 := by
      rw [fetchAt c 4 (by decide) frame2 atPC4]
      simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have knownleft4 : staged4.regs.get? .x13 = some (available c) := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have left4 : (rX_bits (r 13)).run staged4 = .ok (available c) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x13 _ knownleft4]
    have knownright4 : staged4.regs.get? .x14 = some 1 := by
      simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have right4 : (rX_bits (r 14)).run staged4 = .ok 1 staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ knownright4]
    have jump4 : (relativeAddress c.p.base 4) + sign_extend (m := 64) (14 : BitVec 13) = relativeAddress c.p.base 18 := by
      simp [relativeAddress, BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have align4 : Sail.BitVec.access ((relativeAddress c.p.base 4) + sign_extend (m := 64) (14 : BitVec 13)) 0 = 0#1 := by
      rw [jump4]
      exact c.codeAligned 18 (by decide)
    have execute4 : (executeSite (.BTYPE (14, r 14, r 13, .BLTU))).run staged4 =
        .ok (.Retire_Success ()) effect4 := by
      have known : staged4.regs.get? .PC = some (relativeAddress c.p.base 4) := by
        simpa only [staged4, read_put_other _ .nextPC .PC _ (by decide)] using atPC4
      have h := branchLT staged4 (relativeAddress c.p.base 4) 14 14 (available c) 1 known left4 right4
        align4 (zca_of_frame stagedFrame4 c.misa)
      have lt : (available c).toNat < (1 : Word).toNat := Nat.lt_of_not_ge enough
      rw [if_pos lt, jump4] at h
      exact h
    have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 18) := by
      simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step4 : (retireFetched executeSite).run s2 = .ok true s3 :=
      retire_base executeSite 0x00e6e763 (.BTYPE (14, r 14, r 13, .BLTU)) (relativeAddress c.p.base 4) (relativeAddress c.p.base 18) atPC4
        fetch4 (decode4 s2 (landingDisabled c frame2)) execute4 next4
    have trace4 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s3 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 4), none, none))
        (by simp only [observeAt, atPC4, bind, Option.bind]; rw [relativeDelta]; simp [staged4, s2, s1, s0, effect0, staged0, effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step4 k
    let staged18 := put s3 .nextPC ((relativeAddress c.p.base 18) + 2#64)
    let effect18 := put staged18 .x10 2
    let s4 := put effect18 .PC (relativeAddress c.p.base 20)
    have stagedFrame18 : ProtectedFrame c.footprint c.p.entry staged18 :=
      frameSet c frame3 .nextPC _ (by simp [ScratchRegister])
    have effectFrame18 : ProtectedFrame c.footprint c.p.entry effect18 :=
      frameSet c stagedFrame18 .x10 _ (by simp [ScratchRegister])
    have frame4 : ProtectedFrame c.footprint c.p.entry s4 :=
      frameSet c effectFrame18 .PC _ (by simp [ScratchRegister])
    have atPC18 : s3.regs.get? .PC = some (relativeAddress c.p.base 18) := by
      exact read_put _ .PC _
    have fetch18 : (fetch ()).run s3 = .ok (.F_RVC 0x4509) s3 := by
      rw [fetchAt c 18 (by decide) frame3 atPC18]
      simp only [highHalf, show 18 + 4 ≤ bytes.length by decide, if_pos] <;> rfl
    have execute18 : (executeSite (.C_LI (2, r 10))).run staged18 =
        .ok (.Retire_Success ()) effect18 := by
      rfl
    have next18 : effect18.regs.get? .nextPC = some (relativeAddress c.p.base 20) := by
      simp [effect18, staged18, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step18 : (retireFetched executeSite).run s3 = .ok true s4 :=
      retire_compressed executeSite 0x4509 (.C_LI (2, r 10)) (relativeAddress c.p.base 18) (relativeAddress c.p.base 20) atPC18
        fetch18 (decode18 s3 (zca_of_frame frame3 c.misa)) execute18 next18
    have trace18 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s4 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 18), none, none))
        (by simp only [observeAt, atPC18, bind, Option.bind]; rw [relativeDelta]; simp [staged18, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step18 k
    let staged20 := put s4 .nextPC ((relativeAddress c.p.base 20) + 2#64)
    let effect20 := put staged20 .nextPC (c.p.target)
    let s5 := put effect20 .PC (c.p.target)
    have stagedFrame20 : ProtectedFrame c.footprint c.p.entry staged20 :=
      frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
    have effectFrame20 : ProtectedFrame c.footprint c.p.entry effect20 :=
      frameSet c stagedFrame20 .nextPC _ (by simp [ScratchRegister])
    have frame5 : ProtectedFrame c.footprint c.p.entry s5 :=
      frameSet c effectFrame20 .PC _ (by simp [ScratchRegister])
    have atPC20 : s4.regs.get? .PC = some (relativeAddress c.p.base 20) := by
      exact read_put _ .PC _
    have fetch20 : (fetch ()).run s4 = .ok (.F_RVC 0x8082) s4 := by
      rw [fetchAt c 20 (by decide) frame4 atPC20]
      rfl
    have return20 : staged20.regs.get? .x1 = some c.p.target := by
      simp [staged20, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect18, staged18, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]
    have execute20 : (executeSite (.C_JR (r 1))).run staged20 =
        .ok (.Retire_Success ()) effect20 := by
      exact run_link_return staged20 c.p.target _ return20 (read_put _ .nextPC _)
        c.target (zca_of_frame stagedFrame20 c.misa) (landingDisabled c stagedFrame20)
    have next20 : effect20.regs.get? .nextPC = some (c.p.target) := by
      simp [effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step20 : (retireFetched executeSite).run s4 = .ok true s5 :=
      retire_compressed executeSite 0x8082 (.C_JR (r 1)) (relativeAddress c.p.base 20) (c.p.target) atPC20
        fetch20 (decode20 s4 (zca_of_frame frame4 c.misa)) execute20 next20
    have trace20 {tail : List TraceEvent} {t : RAMMachine} (k : Fetched c.p.base s5 tail t) :=
      Fetched.next (head := ((relativeAddress c.p.base 20), none, none))
        (by simp only [observeAt, atPC20, bind, Option.bind]; rw [relativeDelta]; simp [staged20, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect18, staged18, patchRegs, put, Std.ExtDHashMap.get?_insert, c.input, c.count, c.output, c.pc, c.ra]) step20 k
    refine ⟨s5, ?_, ?_, ?_, by simp [expectedTrace, enough], ?_⟩
    · simpa only [expectedTrace, enough, if_neg, List.cons_append, List.nil_append] using
        trace0 (trace2 (trace4 (trace18 (trace20 (Fetched.done s5)))))
    · simp [referenceMemory, writeReference, decodeField, reference, enough]
      rfl
    · refine ⟨read_put _ .PC _, ?_, ?_⟩
      · simp [s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect18, staged18, effect20, staged20, patchRegs, put, Std.ExtDHashMap.get?_insert, statusWord, reference, status, enough]
      · intro reg hp hn ha hd he
        simp only [s5, s4, s3, s2, s1, s0, effect0, staged0, effect2, staged2, effect4, staged4, effect18, staged18, effect20, staged20, patchRegs,
          read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x10 reg _ ha, read_put_other _ .x13 reg _ hd,
          read_put_other _ .x14 reg _ he]
    · iterate 15 apply RetainsRegs.set
      exact RetainsRegs.refl _

private theorem replay : Contract := by
  intro c
  obtain ⟨t,run,mem,ret,bound,_⟩ := replayCase c (Classical.em _)
  exact ⟨t,run,mem,ret,bound⟩

theorem quic_rd8.equal : Expected := by
  exact ⟨replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay⟩

end Quic.Rd8.RISCV64

#print axioms Quic.Rd8.RISCV64.quic_rd8.equal
