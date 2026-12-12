import Proofs.QuicAppPendingRISCV64Exit

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Permission and translation facts for the current instruction's staged state. -/
structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine)
    (addr : Address) (width : Nat) : Prop where
  ordinary : OrdinaryRead mapping s addr width (.Load .Data)
  aligned : addr.toNat % width = 0
  unmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s =
    .ok (.Virtaddr addr) s
  user : s.regs.get? .cur_privilege = some .User
  translation : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ (translationMode .User).run s = .ok mode s

theorem load_word_effect {mapping : LinuxMapping} {s after : RAMMachine}
    {imm : BitVec 12} {src dst : regidx} {pointer : Address}
    (source : (rX_bits src).run s = .ok pointer s)
    (grant : ReadGrant mapping s (pointer + sign_extend (m := 64) imm) 8)
    (dest : (wX_bits dst (mappedBytes mapping (pointer + sign_extend (m := 64) imm) 8)).run s =
      .ok () after) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) after := by
  obtain ⟨status, mode, atStatus, mp, translation⟩ := grant.translation
  have access := registerWordRead src source grant.unmasked status mode atStatus mp
    grant.user translation grant.ordinary grant.aligned
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]

theorem load_byte_effect {mapping : LinuxMapping} {s after : RAMMachine}
    {imm : BitVec 12} {src dst : regidx} {pointer : Address}
    (source : (rX_bits src).run s = .ok pointer s)
    (grant : ReadGrant mapping s (pointer + sign_extend (m := 64) imm) 1)
    (dest : (wX_bits dst ((mappedBytes mapping (pointer + sign_extend (m := 64) imm) 1).zeroExtend 64)).run s =
      .ok () after) :
    (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) after := by
  obtain ⟨status, mode, atStatus, mp, translation⟩ := grant.translation
  have access := registerWidth1Read src source grant.unmasked status mode atStatus mp
    grant.user translation grant.ordinary grant.aligned
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 8, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]

theorem retire_linear {mapping : LinuxMapping} {base : Address} {s after : RAMMachine}
    {off : Nat} (site : off ∈ sites)
    (pc : s.regs.get? .PC = some (address base off))
    (grant : SiteGrant mapping s base off)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = (staged base s off).regs.get? .nextPC) :
    ExactSteps 1 s (advanced base after off) := by
  obtain ⟨enabled, mul⟩ := grant.zmmul
  rw [staged, read_put] at next
  exact .next
    (retire_site site pc grant.aligned grant.fetched grant.compressed grant.landing
      grant.multiply mul effect next) (.done _)

theorem add_effect {s after : RAMMachine} (lhs rhs dst : regidx) (x y : Address)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (written : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [written]
  rfl

set_option maxHeartbeats 1500000 in
theorem enter_arguments {mapping : LinuxMapping} {base state offset mode : Address}
    {footprint : Nat → Prop}
    (q : RAMMachine) (pc : q.regs.get? .PC = some (address base 0))
    (stateReg : q.regs.get? .x10 = some state)
    (offsetReg : q.regs.get? .x11 = some offset)
    (modeReg : q.regs.get? .x12 = some mode)
    (fetch : ∀ m off, ProtectedFrame footprint q m → off ∈ sites → SiteGrant mapping m base off)
    (readOffset : ∀ m, ProtectedFrame footprint q m → ReadGrant mapping m offset 8)
    (readMode : ∀ m, ProtectedFrame footprint q m → ReadGrant mapping m mode 8) :
    ∃ t, ExactSteps 3 q t ∧ t.mem = q.mem ∧ ProtectedFrame footprint q t ∧
      t.regs.get? .PC = some (address base 6) ∧
      t.regs.get? .x11 = some (state + mappedBytes mapping offset 8) ∧
      t.regs.get? .x12 = some (mappedBytes mapping mode 8) := by
  let q0 := staged base q 0
  let offValue := mappedBytes mapping offset 8
  let q1 := advanced base (put q0 .x11 offValue) 0
  let q2 := staged base q1 2
  let conn := offValue + state
  let q3 := advanced base (put q2 .x11 conn) 2
  let q4 := staged base q3 4
  let modeValue := mappedBytes mapping mode 8
  let q5 := advanced base (put q4 .x12 modeValue) 4
  have frame0 : ProtectedFrame footprint q q0 := frame_put _ _ _ _ (by simp [ScratchRegister])
  have frame1 : ProtectedFrame footprint q q1 := frame_trans
    (frame_trans frame0 (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame2 : ProtectedFrame footprint q q2 :=
    frame_trans frame1 (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame3 : ProtectedFrame footprint q q3 := frame_trans
    (frame_trans frame2 (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame4 : ProtectedFrame footprint q q4 :=
    frame_trans frame3 (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame5 : ProtectedFrame footprint q q5 := frame_trans
    (frame_trans frame4 (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have readOff : (rX_bits (r 11)).run q0 = .ok offset q0 := by
    have h : q0.regs.get? .x11 = some offset := by
      unfold q0 staged
      rwa [read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]
  have first : ExactSteps 1 q q1 := by
    apply retire_linear (by decide : 0 ∈ sites) pc (fetch q 0 (frame_refl _ _) (by decide))
    · change (execute_LOAD 0 (r 11) (r 11) false 8).run q0 =
        .ok (.Retire_Success ()) (put q0 .x11 offValue)
      have addr : offset + sign_extend (m := 64) (0#12) = offset := by
        change offset + (0 : Address) = offset
        exact BitVec.add_zero _
      refine load_word_effect (imm := 0#12) readOff (addr.symm ▸ readOffset q0 frame0) ?_
      rw [addr]
      rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)
  have q1pc : q1.regs.get? .PC = some (address base 2) := by
    unfold q1 advanced
    have addr : address base 0 + 2 = address base 2 := by simp [address]
    change (put _ .PC (address base 0 + 2)).regs.get? .PC = _
    rw [addr]
    exact read_put _ _ _
  have readState : (rX_bits (r 10)).run q2 = .ok state q2 := by
    have h : q2.regs.get? .x10 = some state := by
      unfold q2 staged q1 advanced q0 staged
      rwa [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC),
        read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
        read_put_other _ _ _ _ (by decide : Register.x10 ≠ .x11),
        read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]
  have readValue : (rX_bits (r 11)).run q2 = .ok offValue q2 := by
    have h : q2.regs.get? .x11 = some offValue := by
      unfold q2 staged q1 advanced
      rw [read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC),
        read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC)]
      exact read_put _ _ _
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]
  have middle : ExactSteps 1 q1 q3 := by
    apply retire_linear (by decide : 2 ∈ sites) q1pc (fetch q1 2 frame1 (by decide))
    · exact add_effect _ _ _ _ _ readValue readState rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)
  have q3pc : q3.regs.get? .PC = some (address base 4) := by
    unfold q3 advanced
    have addr : address base 2 + 2 = address base 4 := by simp [address, BitVec.add_assoc]
    change (put _ .PC (address base 2 + 2)).regs.get? .PC = _
    rw [addr]
    exact read_put _ _ _
  have readModeArg : (rX_bits (r 12)).run q4 = .ok mode q4 := by
    have h : q4.regs.get? .x12 = some mode := by
      unfold q4 staged q3 advanced q2 staged q1 advanced q0 staged
      simp only [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
        read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),
        read_put_other _ _ _ _ (by decide : Register.x12 ≠ .x11)]
      exact modeReg
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]
  have last : ExactSteps 1 q3 q5 := by
    apply retire_linear (by decide : 4 ∈ sites) q3pc (fetch q3 4 frame3 (by decide))
    · change (execute_LOAD 0 (r 12) (r 12) false 8).run q4 =
        .ok (.Retire_Success ()) (put q4 .x12 modeValue)
      have addr : mode + sign_extend (m := 64) (0#12) = mode := by
        change mode + (0 : Address) = mode
        exact BitVec.add_zero _
      refine load_word_effect (imm := 0#12) readModeArg (addr.symm ▸ readMode q4 frame4) ?_
      rw [addr]
      rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)
  have q5pc : q5.regs.get? .PC = some (address base 6) := by
    unfold q5 advanced
    have addr : address base 4 + 2 = address base 6 := by simp [address, BitVec.add_assoc]
    change (put _ .PC (address base 4 + 2)).regs.get? .PC = _
    rw [addr]
    exact read_put _ _ _
  have q5conn : q5.regs.get? .x11 = some conn := by
    unfold q5 advanced q4 staged q3 advanced
    simp only [read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .x12)]
    exact read_put _ _ _
  have q5mode : q5.regs.get? .x12 = some modeValue := by
    unfold q5 advanced
    rw [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC)]
    exact read_put _ _ _
  refine ⟨q5, (first.append middle).append last, rfl, frame5, q5pc, ?_, q5mode⟩
  simpa only [conn, offValue, BitVec.add_comm] using q5conn

def branchCond (lhs rhs : Address) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem branch_effect (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s)
    (right : (rX_bits rs2).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : bop) (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      .ok (.Retire_Success ()) (if branchCond lhs rhs op then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  rcases supported with rfl | rfl | rfl | rfl
  all_goals
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt, branchCond]
    split <;> rename_i h <;>
      simp [h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]
    all_goals first
      | change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega

def routed (base : Address) (s : RAMMachine) (off target : Nat) (take : Bool) : RAMMachine :=
  if take then put (put (staged base s off) .nextPC (address base target)) .PC (address base target)
  else advanced base (staged base s off) off

theorem retire_branch {mapping : LinuxMapping} {base : Address} {s : RAMMachine} {off target : Nat}
    (site : off ∈ sites) (pc : s.regs.get? .PC = some (address base off))
    (current : SiteGrant mapping s base off) (atStage : SiteGrant mapping (staged base s off) base off)
    (targetAligned : Sail.BitVec.access (address base target) 0 = 0#1)
    (imm : BitVec 13) (lhs rhs : regidx) (x y : Address) (op : bop) (take : Bool)
    (instruction : expand (instructionAt off) = .BTYPE (imm, rhs, lhs, op))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (left : (rX_bits lhs).run (staged base s off) = .ok x (staged base s off))
    (right : (rX_bits rhs).run (staged base s off) = .ok y (staged base s off))
    (compared : branchCond x y op = take) :
    ExactSteps 1 s (routed base s off target take) := by
  have jumpAddr : address base off + sign_extend (m := 64) imm = address base target := by
    simp only [address, BitVec.add_assoc, delta]
  have stagedPC : (staged base s off).regs.get? .PC = some (address base off) := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)]
  have effect := branch_effect (staged base s off) (address base off) imm lhs rhs x y stagedPC left right
    (jumpAddr.symm ▸ targetAligned) atStage.compressed op supported
  rw [jumpAddr, compared] at effect
  cases take
  · unfold routed
    apply retire_linear site pc current
    · unfold executeSite
      rw [instruction]
      exact effect
    · rfl
  · obtain ⟨setting, zmmul⟩ := current.zmmul
    have branchResult : (executeSite (instructionAt off)).run (staged base s off) =
        .ok (.Retire_Success ()) (put (staged base s off) .nextPC (address base target)) := by
      unfold executeSite
      rw [instruction]
      exact effect
    exact .next (retire_site site pc current.aligned current.fetched current.compressed current.landing
      current.multiply zmmul branchResult (read_put _ _ _)) (.done _)

/-- After resolving the two pointer arguments, the compressed mode branch
takes the control-only prefix for a zero word and the establish gate otherwise. -/
theorem select_mode {mapping : LinuxMapping} {base mode : Address} {s : RAMMachine}
    (pc : s.regs.get? .PC = some (address base 6))
    (modeReg : s.regs.get? .x12 = some mode)
    (current : SiteGrant mapping s base 6) (atStage : SiteGrant mapping (staged base s 6) base 6)
    (targetAligned : Sail.BitVec.access (address base 32) 0 = 0#1) :
    ∃ t, ExactSteps 1 s t ∧ t.regs.get? .PC = some (address base (if mode = 0 then 32 else 8)) ∧
      t.mem = s.mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → t.regs.get? reg = s.regs.get? reg) := by
  let take := mode == 0
  let t := routed base s 6 32 take
  have atMode : (staged base s 6).regs.get? .x12 = some mode := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)]
  have source : (rX_bits (r 12)).run (staged base s 6) = .ok mode (staged base s 6) := by
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atMode]
  have ran : ExactSteps 1 s t :=
    retire_branch (by decide) pc current atStage targetAligned 26 (r 12) (r 0) mode 0 .BEQ
      take rfl (Or.inr (Or.inr (Or.inl rfl))) (by decide) source rfl rfl
  refine ⟨t, ran, ?_, ?_, ?_⟩
  · by_cases pig : mode = 0
    · simp only [t, routed, take, if_pos pig, pig, BEq.rfl]
      exact read_put _ _ _
    · have strict : take = false := beq_eq_false_iff_ne.mpr pig
      simp only [t, routed, strict, if_false, advanced, if_neg pig]
      have addr : address base 6 + 2 = address base 8 := by simp [address, BitVec.add_assoc]
      change (put _ .PC (address base 6 + 2)).regs.get? .PC = _
      rw [addr]
      exact read_put _ _ _
  · cases h : take <;> simp only [t, routed, h, if_false, if_true] <;> rfl
  · intro reg hp hn
    cases h : take <;> simp only [t, routed, h, Bool.false_eq_true, if_false, if_true, advanced, staged,
      read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn]

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.enter_arguments
#print axioms Quic.AppPending.RISCV64.select_mode
