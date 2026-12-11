import Expected.QuicPTOPeriodUncappedRISCV64Invalid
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

private theorem readMapped (c : Context) {s : RAMMachine} (reg : regidx)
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

private theorem frameSet (c : Context) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem bltuEffect (c : Context) {s : RAMMachine} (left right : Word)
    (imm : BitVec 13) (rs1 rs2 : BitVec 5) (off target : Nat)
    (atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (lhs : (rX_bits (r rs1)).run s = .ok left s)
    (rhs : (rX_bits (r rs2)).run s = .ok right s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ offsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BLTU).run s = .ok (.Retire_Success ())
      (if left.toNat < right.toNat then put s .nextPC (relativeAddress c.p.base target) else s) := by
  have jump := permit_jump s _ (c.codeAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, lhs, rhs, run_pure, run_read s .PC _ atPC, dest, jump]
  by_cases h : left.toNat < right.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]

private theorem branchOffset (c : Context) (off count : Nat) (imm : BitVec 13)
    (positive : sign_extend (m := 64) imm = BitVec.ofNat 64 count) :
    relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base (off + count) := by
  rw [positive, relativeAdvance]

private theorem traceAt (c : Context) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (nonzero : off % 2^64 ≠ 0) :
    observeAt c.p.base s = some (relativeAddress c.p.base off, none, none) := by
  simp only [observeAt, pc, bind, Option.bind]
  rw [relativeDelta, if_neg nonzero]
  rfl

private theorem readReg11 (s : RAMMachine) (a : Word) (h : s.regs.get? .x11 = some a) :
    (rX_bits (r 11)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ h]

private theorem readReg13 (s : RAMMachine) (a : Word) (h : s.regs.get? .x13 = some a) :
    (rX_bits (r 13)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ h]

theorem invalid_space_equal : ExpectedInvalidSpace := by
  intro c bad
  let space := (inputs c).space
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
  have exe0 : (executeSite (.C_LD (0, cr 3, cr 3))).run s0 = .ok (.Retire_Success ()) e0 := by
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
  have step0 : (retireFetched executeSite).run q0 = .ok true q2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3)) (addressAt 0) (addressAt 2) pc0 fetch0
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
  have exe2 : (executeSite (.C_LI (2, r 13))).run s2 = .ok (.Retire_Success ()) e2 := rfl
  have next2 : e2.regs.get? .nextPC = some (addressAt 4) := by
    simp [e2, s2, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeSite).run q2 = .ok true q4 :=
    retire_compressed executeSite 0x4689 (.C_LI (2, r 13)) (addressAt 2) (addressAt 4) pc2 fetch2
      (decode2 q2 (zca_of_frame frame2 c.misa)) exe2 next2

  let s4 := put q4 .nextPC (addressAt 4 + 4#64)
  let e4 := put s4 .nextPC (addressAt 96)
  let q96 := put e4 .PC (addressAt 96)
  have sf4 := frameSet c frame4 .nextPC (addressAt 4 + 4#64) (by simp [ScratchRegister])
  have ef4 := frameSet c sf4 .nextPC (addressAt 96) (by simp [ScratchRegister])
  have frame96 := frameSet c ef4 .PC (addressAt 96) (by simp [ScratchRegister])
  have pc96 : q96.regs.get? .PC = some (addressAt 96) := read_put _ .PC _
  have fetch4 : (fetch ()).run q4 = .ok (.F_Base 0x04b6ee63) q4 := by
    rw [fetchAt c 4 (by decide) frame4 pc4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe4 : (executeSite (.BTYPE (92, r 11, r 13, .BLTU))).run s4 =
      .ok (.Retire_Success ()) e4 := by
    have lhs := readReg13 s4 2 (by simp [s4, q4, e2, s2, put, Std.ExtDHashMap.get?_insert])
    have rhs := readReg11 s4 space (by
      simp [s4, q4, e2, s2, q2, e0, s0, put, Std.ExtDHashMap.get?_insert])
    have effect := bltuEffect c 2 space 92 13 11 4 96
      (by simp [s4, q4, addressAt, put, Std.ExtDHashMap.get?_insert]) lhs rhs
      (branchOffset c 4 92 92 rfl) (by decide) sf4
    change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) (if 2 < space.toNat then e4 else s4) at effect
    have isBad : 2 < space.toNat := bad
    rw [if_pos isBad] at effect
    exact effect
  have step4 : (retireFetched executeSite).run q4 = .ok true q96 :=
    retire_base executeSite 0x04b6ee63 (.BTYPE (92, r 11, r 13, .BLTU)) (addressAt 4) (addressAt 96) pc4 fetch4
      (decode4 q4 (landingDisabled c frame4)) exe4 (read_put _ .nextPC _)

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
  have exe96 : (executeSite (.C_LI (2, r 10))).run s96 = .ok (.Retire_Success ()) e96 := rfl
  have next96 : e96.regs.get? .nextPC = some (addressAt 98) := by
    simp [e96, s96, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step96 : (retireFetched executeSite).run q96 = .ok true q98 :=
    retire_compressed executeSite 0x4509 (.C_LI (2, r 10)) (addressAt 96) (addressAt 98) pc96 fetch96
      (decode96 q96 (zca_of_frame frame96 c.misa)) exe96 next96

  let s98 := put q98 .nextPC (addressAt 98 + 2#64)
  let e98 := put s98 .nextPC c.p.target
  let t := put e98 .PC c.p.target
  have sf98 := frameSet c frame98 .nextPC (addressAt 98 + 2#64) (by simp [ScratchRegister])
  have fetch98 : (fetch ()).run q98 = .ok (.F_RVC 0x8082) q98 := by
    rw [fetchAt c 98 (by decide) frame98 pc98]
    rfl
  have exe98 : (executeSite (.C_JR (r 1))).run s98 = .ok (.Retire_Success ()) e98 := by
    apply run_link_return s98 _ _
      (by simp [s98, q98, e96, s96, q96, e4, s4, q4, e2, s2, q2, e0, s0, q0,
        put, Std.ExtDHashMap.get?_insert, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame sf98 c.misa) (landingDisabled c sf98)
  have step98 : (retireFetched executeSite).run q98 = .ok true t :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1)) (addressAt 98) c.p.target pc98 fetch98
      (decode98 q98 (zca_of_frame frame98 c.misa)) exe98 (read_put _ .nextPC _)

  refine ⟨t, ?_, rfl, ?_⟩
  · unfold expectedTrace
    refine Fetched.next (t := q2) ?_ step0 ?_
    · simp [observeAt, q0, c.pc, c.space, relativeAddress]
      have bound := c.p.base.isLt
      omega
    · exact .next (traceAt c q2 2 pc2 (by decide)) step2
        (.next (traceAt c q4 4 pc4 (by decide)) step4
          (.next (traceAt c q96 96 pc96 (by decide)) step96
              (.next (traceAt c q98 98 pc98 (by decide)) step98 (.done t))))
  · have outcome : result (inputs c) = (2, none) := by
      simp [result, period, show ¬ (inputs c).space.toNat ≤ 2 by omega]
    refine ⟨read_put _ .PC _, ?_, ?_⟩
    · rw [outcome]
      simp [t, e98, s98, q98, e96, put, Std.ExtDHashMap.get?_insert]
    · intro reg hp hn h10 h11 h13
      simp only [t, e98, s98, q98, e96, s96, q96, e4, s4, q4, e2, s2, q2, e0, s0, q0,
        read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ h10, read_put_other _ .x11 reg _ h11,
        read_put_other _ .x13 reg _ h13]

#print axioms invalid_space_equal

end Quic.PTOPeriodUncapped.RISCV64
