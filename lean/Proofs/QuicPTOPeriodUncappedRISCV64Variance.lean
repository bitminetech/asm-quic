import Expected.QuicPTOPeriodUncappedRISCV64Variance
import Proofs.QuicPTOPeriodUncappedReference
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

set_option linter.unusedSimpArgs false

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x618c).run s = .ok (.C_LD (0, cr 3, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4689).run s = .ok (.C_LI (2, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode96 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4509).run s = .ok (.C_LI (2, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode98 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x04b6ee63).run s = .ok (.BTYPE (92, r 11, r 13, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x04b6ee63#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem fetchAt (c : FullContext) {s : RAMMachine} (i : Nat) (hi : i ∈ allOffsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  obtain ⟨word, low, upper⟩ := c.allScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.allCode i hi) c.misa pc (c.allAligned i hi)

private theorem landingDisabled (c : FullContext) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem readMapped (c : FullContext) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : a = c.p.spacePtr)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  rw [which] at address aligned ⊢
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.readScope c.readable
  have unm := c.platform.transformLoad _ _ _ frame.1 c.unmasked
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem relativeDelta (base : Address) (n : Nat) :
    ((relativeAddress base n) - base).toNat = n % 2^64 := by
  rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
  exact BitVec.toNat_ofNat _ _

private theorem relativeAdvance (base : Address) (n m : Nat) :
    relativeAddress base n + BitVec.ofNat 64 m = relativeAddress base (n+m) := by
  simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]

private theorem frameSet (c : FullContext) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem bltuEffect (c : FullContext) {s : RAMMachine} (left right : Word)
    (imm : BitVec 13) (rs1 rs2 : BitVec 5) (off target : Nat)
    (atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (lhs : (rX_bits (r rs1)).run s = .ok left s)
    (rhs : (rX_bits (r rs2)).run s = .ok right s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ allOffsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BLTU).run s = .ok (.Retire_Success ())
      (if left.toNat < right.toNat then put s .nextPC (relativeAddress c.p.base target) else s) := by
  have jump := permit_jump s _ (c.allAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, lhs, rhs, run_pure, run_read s .PC _ atPC, dest, jump]
  by_cases h : left.toNat < right.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]

private theorem branchOffset (c : FullContext) (off count : Nat) (imm : BitVec 13)
    (positive : sign_extend (m := 64) imm = BitVec.ofNat 64 count) :
    relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base (off + count) := by
  rw [positive, relativeAdvance]

private theorem readReg11 (s : RAMMachine) (a : Word) (h : s.regs.get? .x11 = some a) :
    (rX_bits (r 11)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ h]

private theorem readReg13 (s : RAMMachine) (a : Word) (h : s.regs.get? .x13 = some a) :
    (rX_bits (r 13)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ h]

private theorem readConnection (c : FullContext) {s : RAMMachine} (reg : regidx)
    (pointer immediate offset : Address) (address : pointer + immediate = c.p.conn + offset)
    (which : offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset])
    (aligned : (c.p.conn + offset).toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (c.p.conn + offset) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 (c.connScope offset which) (c.connReadable offset which)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.connUnmasked offset which)
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem alignAdd (pointer offset : Address)
    (p : pointer.toNat % 8 = 0) (o : offset.toNat % 8 = 0) : (pointer + offset).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, o]

private theorem readReg10 (s : RAMMachine) (a : Word) (h : s.regs.get? .x10 = some a) :
    (rX_bits (r 10)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ h]

private theorem readReg14 (s : RAMMachine) (a : Word) (h : s.regs.get? .x14 = some a) :
    (rX_bits (r 14)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ h]

private theorem readReg15 (s : RAMMachine) (a : Word) (h : s.regs.get? .x15 = some a) :
    (rX_bits (r 15)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ h]

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50793).run s = .ok (.ITYPE (2047, r 10, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0e97b683).run s = .ok (.LOAD (233, r 15, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x03e6d713).run s = .ok (.SHIFTIOP (62, r 13, r 14, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe731).run s = .ok (.C_BNEZ (38, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem traceSkip (c : FullContext) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (skip : off % 2^64 ∉ ([0,12,34,52,66,90] : List Nat)) :
    observeFull c.p.base s = some (relativeAddress c.p.base off, none, none) := by
  simp only [observeFull, pc, bind, Option.bind, relativeDelta]
  split
  all_goals first | rfl | simp_all


theorem variance_overflow_equal : ExpectedVariance := by
  intro c valid bad
  let space := (inputs c.toContext).space
  let addressAt := relativeAddress c.p.base
  let q0 := c.p.entry
  have frame0 : ProtectedFrame c.footprint q0 q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (addressAt 0) := by simpa [q0, addressAt, relativeAddress] using c.pc

  let s0 := put q0 .nextPC (addressAt 0 + 2#64)
  let e0 := put s0 .x11 space
  let q2 := put e0 .PC (addressAt 2)
  have sf0 := frameSet c frame0 .nextPC (addressAt 0 + 2#64) (by simp [ScratchRegister])
  have ef0 := frameSet c sf0 .x11 space (by simp [ScratchRegister])
  have frame2 := frameSet c ef0 .PC (addressAt 2) (by simp [ScratchRegister])
  have pc2 : q2.regs.get? .PC = some (addressAt 2) := read_put _ .PC _
  have fetch0 : (fetch ()).run q0 = .ok (.F_RVC 0x618c) q0 := by
    rw [fetchAt c 0 (by decide) frame0 pc0]
    rfl
  have exe0 : (executeFull (.C_LD (0, cr 3, cr 3))).run s0 = .ok (.Retire_Success ()) e0 := by
    have hsrc : s0.regs.get? .x11 = some c.p.spacePtr := by
      simp [s0, q0, put, Std.ExtDHashMap.get?_insert, c.space]
    have access := readMapped c (r 11) c.p.spacePtr 0 c.p.spacePtr (by simp)
      rfl c.spaceExtent.1 sf0 (readReg11 s0 _ hsrc)
    change (execute_LOAD 0 (r 11) (r 11) false 8).run s0 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s0 = .ok () s0 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next0 : e0.regs.get? .nextPC = some (addressAt 2) := by
    simp [e0, s0, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeFull).run q0 = .ok true q2 :=
    retire_compressed executeFull 0x618c (.C_LD (0, cr 3, cr 3)) (addressAt 0) (addressAt 2) pc0 fetch0
      (decode0 q0 (zca_of_frame frame0 c.misa)) exe0 next0

  let s2 := put q2 .nextPC (addressAt 2 + 2#64)
  let e2 := put s2 .x13 2
  let q4 := put e2 .PC (addressAt 4)
  have sf2 := frameSet c frame2 .nextPC (addressAt 2 + 2#64) (by simp [ScratchRegister])
  have ef2 := frameSet c sf2 .x13 2 (by simp [ScratchRegister])
  have frame4 := frameSet c ef2 .PC (addressAt 4) (by simp [ScratchRegister])
  have pc4 : q4.regs.get? .PC = some (addressAt 4) := read_put _ .PC _
  have fetch2 : (fetch ()).run q2 = .ok (.F_RVC 0x4689) q2 := by
    rw [fetchAt c 2 (by decide) frame2 pc2]
    rfl
  have exe2 : (executeFull (.C_LI (2, r 13))).run s2 = .ok (.Retire_Success ()) e2 := rfl
  have next2 : e2.regs.get? .nextPC = some (addressAt 4) := by
    simp [e2, s2, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeFull).run q2 = .ok true q4 :=
    retire_compressed executeFull 0x4689 (.C_LI (2, r 13)) (addressAt 2) (addressAt 4) pc2 fetch2
      (decode2 q2 (zca_of_frame frame2 c.misa)) exe2 next2

  let s4 := put q4 .nextPC (addressAt 4 + 4#64)
  let q8 := put s4 .PC (addressAt 8)
  have sf4 := frameSet c frame4 .nextPC (addressAt 4 + 4#64) (by simp [ScratchRegister])
  have frame8 := frameSet c sf4 .PC (addressAt 8) (by simp [ScratchRegister])
  have pc8 : q8.regs.get? .PC = some (addressAt 8) := read_put _ .PC _
  have fetch4 : (fetch ()).run q4 = .ok (.F_Base 0x04b6ee63) q4 := by
    rw [fetchAt c 4 (by decide) frame4 pc4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe4 : (executeFull (.BTYPE (92, r 11, r 13, .BLTU))).run s4 =
      .ok (.Retire_Success ()) s4 := by
    have lhs := readReg13 s4 2 (by simp [s4, q4, e2, s2, put, Std.ExtDHashMap.get?_insert])
    have rhs := readReg11 s4 space (by simp [s4, q4, e2, s2, q2, e0, s0, put, Std.ExtDHashMap.get?_insert])
    have effect := bltuEffect c 2 space 92 13 11 4 96
      (by simp [s4, q4, addressAt, put, Std.ExtDHashMap.get?_insert]) lhs rhs
      (branchOffset c 4 92 92 rfl) (by decide) sf4
    change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ())
      (if 2 < space.toNat then put s4 .nextPC (addressAt 96) else s4) at effect
    have notBad : ¬ 2 < space.toNat := by change ¬ 2 < (inputs c.toContext).space.toNat; omega
    rw [if_neg notBad] at effect
    exact effect
  have next4 : s4.regs.get? .nextPC = some (addressAt 8) := by
    have add : addressAt 4 + 4#64 = addressAt 8 := relativeAdvance c.p.base 4 4
    exact add ▸ read_put q4 .nextPC (addressAt 4 + 4#64)
  have step4 : (retireFetched executeFull).run q4 = .ok true q8 :=
    retire_base executeFull 0x04b6ee63 (.BTYPE (92, r 11, r 13, .BLTU)) (addressAt 4) (addressAt 8) pc4 fetch4
      (decode4 q4 (landingDisabled c frame4)) exe4 next4

  let s8 := put q8 .nextPC (addressAt 8 + 4#64)
  let biased := c.p.conn + 2047
  let e8 := put s8 .x15 biased
  let q12 := put e8 .PC (addressAt 12)
  have sf8 := frameSet c frame8 .nextPC (addressAt 8 + 4#64) (by simp [ScratchRegister])
  have ef8 := frameSet c sf8 .x15 biased (by simp [ScratchRegister])
  have frame12 := frameSet c ef8 .PC (addressAt 12) (by simp [ScratchRegister])
  have pc12 : q12.regs.get? .PC = some (addressAt 12) := read_put _ .PC _
  have fetch8 : (fetch ()).run q8 = .ok (.F_Base 0x7ff50793) q8 := by
    rw [fetchAt c 8 (by decide) frame8 pc8]
    simp only [highHalf, show 8 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe8 : (executeFull (.ITYPE (2047, r 10, r 15, .ADDI))).run s8 = .ok (.Retire_Success ()) e8 := by
    have connAt : s8.regs.get? .x10 = some c.p.conn := by
      simp [s8, q8, s4, q4, e2, s2, q2, e0, s0, q0, put, Std.ExtDHashMap.get?_insert, c.conn]
    change (execute_ITYPE 2047 (r 10) (r 15) .ADDI).run s8 = _
    simp only [execute_ITYPE, run_bind, run_pure, readReg10 s8 _ connAt]
    rfl
  have next8 : e8.regs.get? .nextPC = some (addressAt 12) := by
    simp [e8, s8, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step8 : (retireFetched executeFull).run q8 = .ok true q12 :=
    retire_base executeFull 0x7ff50793 (.ITYPE (2047, r 10, r 15, .ADDI)) (addressAt 8) (addressAt 12)
      pc8 fetch8 (decode8 q8 (landingDisabled c frame8)) exe8 next8

  let variance := (inputs c.toContext).variance
  let s12 := put q12 .nextPC (addressAt 12 + 4#64)
  let e12 := put s12 .x13 variance
  let q16 := put e12 .PC (addressAt 16)
  have sf12 := frameSet c frame12 .nextPC (addressAt 12 + 4#64) (by simp [ScratchRegister])
  have ef12 := frameSet c sf12 .x13 variance (by simp [ScratchRegister])
  have frame16 := frameSet c ef12 .PC (addressAt 16) (by simp [ScratchRegister])
  have pc16 : q16.regs.get? .PC = some (addressAt 16) := read_put _ .PC _
  have fetch12 : (fetch ()).run q12 = .ok (.F_Base 0x0e97b683) q12 := by
    rw [fetchAt c 12 (by decide) frame12 pc12]
    simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe12 : (executeFull (.LOAD (233, r 15, r 13, false, 8))).run s12 = .ok (.Retire_Success ()) e12 := by
    have source : s12.regs.get? .x15 = some biased := by
      simp [s12, q12, e8, put, Std.ExtDHashMap.get?_insert]
    have ea : biased + 233#64 = c.p.conn + varianceOffset := by
      change (c.p.conn + 2047#64) + 233#64 = c.p.conn + 2280#64
      bv_omega
    have access := readConnection c (r 15) biased 233 varianceOffset ea (by decide)
      (alignAdd _ _ c.stateExtent.1 (by decide)) sf12 (readReg15 s12 _ source)
    change (execute_LOAD 233 (r 15) (r 13) false 8).run s12 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s12 = .ok () s12 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next12 : e12.regs.get? .nextPC = some (addressAt 16) := by
    simp [e12, s12, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step12 : (retireFetched executeFull).run q12 = .ok true q16 :=
    retire_base executeFull 0x0e97b683 (.LOAD (233, r 15, r 13, false, 8)) (addressAt 12) (addressAt 16)
      pc12 fetch12 (decode12 q12 (landingDisabled c frame12)) exe12 next12

  let s16 := put q16 .nextPC (addressAt 16 + 4#64)
  let shifted := variance >>> (62 : Nat)
  let e16 := put s16 .x14 shifted
  let q20 := put e16 .PC (addressAt 20)
  have sf16 := frameSet c frame16 .nextPC (addressAt 16 + 4#64) (by simp [ScratchRegister])
  have ef16 := frameSet c sf16 .x14 shifted (by simp [ScratchRegister])
  have frame20 := frameSet c ef16 .PC (addressAt 20) (by simp [ScratchRegister])
  have pc20 : q20.regs.get? .PC = some (addressAt 20) := read_put _ .PC _
  have fetch16 : (fetch ()).run q16 = .ok (.F_Base 0x03e6d713) q16 := by
    rw [fetchAt c 16 (by decide) frame16 pc16]
    simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe16 : (executeFull (.SHIFTIOP (62, r 13, r 14, .SRLI))).run s16 = .ok (.Retire_Success ()) e16 := by
    have source : s16.regs.get? .x13 = some variance := by
      simp [s16, q16, e12, put, Std.ExtDHashMap.get?_insert]
    change (execute_SHIFTIOP 62 (r 13) (r 14) .SRLI).run s16 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, readReg13 s16 _ source]
    rfl
  have next16 : e16.regs.get? .nextPC = some (addressAt 20) := by
    simp [e16, s16, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeFull).run q16 = .ok true q20 :=
    retire_base executeFull 0x03e6d713 (.SHIFTIOP (62, r 13, r 14, .SRLI)) (addressAt 16) (addressAt 20)
      pc16 fetch16 (decode16 q16 (landingDisabled c frame16)) exe16 next16

  let s20 := put q20 .nextPC (addressAt 20 + 2#64)
  let e20 := put s20 .nextPC (addressAt 96)
  let q96 := put e20 .PC (addressAt 96)
  have sf20 := frameSet c frame20 .nextPC (addressAt 20 + 2#64) (by simp [ScratchRegister])
  have ef20 := frameSet c sf20 .nextPC (addressAt 96) (by simp [ScratchRegister])
  have frame96 := frameSet c ef20 .PC (addressAt 96) (by simp [ScratchRegister])
  have pc96 : q96.regs.get? .PC = some (addressAt 96) := read_put _ .PC _
  have fetch20 : (fetch ()).run q20 = .ok (.F_RVC 0xe731) q20 := by
    rw [fetchAt c 20 (by decide) frame20 pc20]
    rfl
  have exe20 : (executeFull (.C_BNEZ (38, cr 6))).run s20 = .ok (.Retire_Success ()) e20 := by
    have source : s20.regs.get? .x14 = some shifted := by
      simp [s20, q20, e16, put, Std.ExtDHashMap.get?_insert]
    have atPC : s20.regs.get? .PC = some (addressAt 20) := by
      simp [s20, q20, put, Std.ExtDHashMap.get?_insert]
    have dest := branchOffset c 20 76 76 rfl
    have jump := permit_jump s20 _ (c.allAligned 96 (by decide)) (zca_of_frame sf20 c.misa)
    have h : shifted ≠ 0#64 := bad
    change (execute_BTYPE 76 (r 0) (r 14) .BNE).run s20 = _
    have readZero : (rX_bits (r 0)).run s20 = .ok 0 s20 := rfl
    simp only [execute_BTYPE, run_bind, readReg14 s20 _ source, readZero, run_pure]
    simp [h, run_bind, run_pure, run_read s20 .PC _ atPC]
    change (jump_to (relativeAddress c.p.base 20 + sign_extend (m := 64) 76)).run s20 = _
    rw [dest, jump]
  have step20 : (retireFetched executeFull).run q20 = .ok true q96 :=
    retire_compressed executeFull 0xe731 (.C_BNEZ (38, cr 6)) (addressAt 20) (addressAt 96) pc20 fetch20
      (decode20 q20 (zca_of_frame frame20 c.misa)) exe20 (read_put _ .nextPC _)
  let s96 := put q96 .nextPC (addressAt 96 + 2#64)
  let e96 := put s96 .x10 2
  let q98 := put e96 .PC (addressAt 98)
  have sf96 := frameSet c frame96 .nextPC (addressAt 96 + 2#64) (by simp [ScratchRegister])
  have ef96 := frameSet c sf96 .x10 2 (by simp [ScratchRegister])
  have frame98 := frameSet c ef96 .PC (addressAt 98) (by simp [ScratchRegister])
  have pc98 : q98.regs.get? .PC = some (addressAt 98) := read_put _ .PC _
  have fetch96 : (fetch ()).run q96 = .ok (.F_RVC 0x4509) q96 := by
    rw [fetchAt c 96 (by decide) frame96 pc96]
    rfl
  have exe96 : (executeFull (.C_LI (2, r 10))).run s96 = .ok (.Retire_Success ()) e96 := rfl
  have next96 : e96.regs.get? .nextPC = some (addressAt 98) := by
    simp [e96, s96, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step96 : (retireFetched executeFull).run q96 = .ok true q98 :=
    retire_compressed executeFull 0x4509 (.C_LI (2, r 10)) (addressAt 96) (addressAt 98) pc96 fetch96
      (decode96 q96 (zca_of_frame frame96 c.misa)) exe96 next96

  let s98 := put q98 .nextPC (addressAt 98 + 2#64)
  let e98 := put s98 .nextPC c.p.target
  let t := put e98 .PC c.p.target
  have sf98 := frameSet c frame98 .nextPC (addressAt 98 + 2#64) (by simp [ScratchRegister])
  have fetch98 : (fetch ()).run q98 = .ok (.F_RVC 0x8082) q98 := by
    rw [fetchAt c 98 (by decide) frame98 pc98]
    rfl
  have exe98 : (executeFull (.C_JR (r 1))).run s98 = .ok (.Retire_Success ()) e98 := by
    apply run_link_return s98 _ _
      (by simp [s98, q98, e96, s96, q96, e20, s20, q20, e16, s16, q16, e12, s12, q12, e8, s8, q8, s4, q4, e2, s2, q2, e0, s0, q0,
        put, Std.ExtDHashMap.get?_insert, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame sf98 c.misa) (landingDisabled c sf98)
  have step98 : (retireFetched executeFull).run q98 = .ok true t :=
    retire_compressed executeFull 0x8082 (.C_JR (r 1)) (addressAt 98) c.p.target pc98 fetch98
      (decode98 q98 (zca_of_frame frame98 c.misa)) exe98 (read_put _ .nextPC _)

  refine ⟨t, ?_, rfl, ?_, rfl⟩
  · unfold varianceTrace
    refine FetchedFull.next (t := q2) ?_ step0 ?_
    · change observeFull c.p.base c.p.entry = _
      simp only [observeFull, c.pc, bind, Option.bind, BitVec.sub_self, BitVec.toNat_zero, c.space]
      simp [addressAt, relativeAddress]
    refine .next (traceSkip c q2 2 pc2 (by decide)) step2 ?_
    refine .next (traceSkip c q4 4 pc4 (by decide)) step4 ?_
    refine .next (traceSkip c q8 8 pc8 (by decide)) step8 ?_
    refine .next (t := q16) ?_ step12 ?_
    · have at12 : q12.regs.get? .PC = some (relativeAddress c.p.base 12) := pc12
      simp only [observeFull, at12, bind, Option.bind, relativeDelta]
      change (do
        let a ← q12.regs.get? .x15
        pure (addressAt 12, some (a + 233, 8), none)) = _
      have biasRead : q12.regs.get? .x15 = some biased := by
        simp [q12, e8, put, Std.ExtDHashMap.get?_insert]
      rw [biasRead]
      change some (addressAt 12, some ((c.p.conn + 2047#64) + 233#64, 8), none) =
        some (addressAt 12, some (c.p.conn + 2280#64, 8), none)
      rw [BitVec.add_assoc]
      rfl
    exact .next (traceSkip c q16 16 pc16 (by decide)) step16
      (.next (traceSkip c q20 20 pc20 (by decide)) step20
        (.next (traceSkip c q96 96 pc96 (by decide)) step96
          (.next (traceSkip c q98 98 pc98 (by decide)) step98 (.done t))))
  · have outcome : result (inputs c.toContext) = (2, none) := by
      rw [← checkedPeriod_eq]
      change (if 2 < (inputs c.toContext).space.toNat ∨ (inputs c.toContext).variance >>> (62 : Nat) ≠ 0
        then (2, none) else _) = _
      rw [if_pos (Or.inr bad)]
    refine ⟨read_put _ .PC _, ?_, ?_⟩
    · rw [outcome]
      simp [t, e98, s98, q98, e96, put, Std.ExtDHashMap.get?_insert]
    · intro reg h
      obtain ⟨hp, hn, h10, h11, h13, h14, h15, h16⟩ := h
      simp only [t, e98, s98, q98, e96, s96, q96, e20, s20, q20, e16, s16, q16, e12, s12,
        q12, e8, s8, q8, s4, q4, e2, s2, q2, e0, s0, q0,
        read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ h10, read_put_other _ .x11 reg _ h11,
        read_put_other _ .x13 reg _ h13, read_put_other _ .x14 reg _ h14,
        read_put_other _ .x15 reg _ h15]

#print axioms variance_overflow_equal

end Quic.PTOPeriodUncapped.RISCV64
