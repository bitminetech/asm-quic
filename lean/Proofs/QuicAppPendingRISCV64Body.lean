import Proofs.QuicAppPendingRISCV64Exit

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {allow : ReadPolicy}

/-- The checked RV64 image uses x31 to synthesize the three large connection
offsets. All other control registers outside the ordinary scratch set remain fixed. -/
def BodyFrame (footprint : Nat → Prop) (s t : RAMMachine) : Prop :=
  (∀ reg, ¬ScratchRegister reg → reg ≠ .x31 → s.regs.get? reg = t.regs.get? reg) ∧
  ∀ index, footprint index → s.mem[index]? = t.mem[index]?

theorem bodyFrame_refl (footprint : Nat → Prop) (s : RAMMachine) : BodyFrame footprint s s :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem bodyFrame_trans {footprint : Nat → Prop} {s t u : RAMMachine}
    (first : BodyFrame footprint s t) (last : BodyFrame footprint t u) : BodyFrame footprint s u :=
  ⟨fun reg scratch x31 => (first.1 reg scratch x31).trans (last.1 reg scratch x31),
    fun index kept => (first.2 index kept).trans (last.2 index kept)⟩

theorem bodyFrame_of_kept {footprint : Nat → Prop} {s t : RAMMachine}
    (frame : ProtectedFrame footprint s t) : BodyFrame footprint s t :=
  ⟨fun reg scratch _ => frame.1 reg scratch, frame.2⟩

theorem bodyFrame_put (footprint : Nat → Prop) (s : RAMMachine) (dest : Register)
    (value : RegisterType dest) (scratch : ScratchRegister dest ∨ dest = .x31) :
    BodyFrame footprint s (put s dest value) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro reg kept separate
  have distinct : reg ≠ dest := by
    intro same
    subst dest
    exact scratch.elim kept separate
  exact (read_put_other _ _ _ _ distinct).symm

theorem load_word_effect {mapping : LinuxMapping} {s after : RAMMachine}
    {imm : BitVec 12} {src dst : regidx} {pointer : Address}
    (source : (rX_bits src).run s = .ok pointer s)
    (grant : ReadGrant allow mapping s (pointer + sign_extend (m := 64) imm) 8)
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
    (grant : ReadGrant allow mapping s (pointer + sign_extend (m := 64) imm) 1)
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

theorem stageBodyFrame {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off : Nat} (frame : BodyFrame footprint entry s) :
    BodyFrame footprint entry (staged base s off) :=
  bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))

theorem retire_linear {mapping : LinuxMapping} {base : Address} {s after : RAMMachine}
    {off : Nat} (site : off ∈ sites)
    (pc : s.regs.get? .PC = some (address base off))
    (grant : SiteGrant mapping s base off)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = (staged base s off).regs.get? .nextPC)
    (quiet : ambient after = ambient s)
    (output : after.regs.get? .x13 = s.regs.get? .x13)
    (read : ReadAt allow base off s)
    (flow : FlowReady base off s (advanced base after off) := by trivial)
    (link : after.regs.get? .x1 = s.regs.get? .x1 := by
      simp only [staged, linkAfterPut (by decide : Register.nextPC ≠ .x1),
        linkAfterPut (by decide : Register.x11 ≠ .x1), linkAfterPut (by decide : Register.x12 ≠ .x1)]) :
    ExactSteps allow base 1 s (advanced base after off) := by
  obtain ⟨enabled, mul⟩ := grant.zmmul
  rw [staged, read_put] at next
  exact .next site pc
    (retire_site site pc grant.aligned grant.fetched grant.compressed grant.landing
      grant.multiply mul effect next) quiet (by simpa [advanced, outputAfterPut (by decide : Register.PC ≠ .x13)] using output) read ⟨⟨_, _, effect, next, rfl⟩, flow, (linkAfterPut (by decide : Register.PC ≠ .x1) _ _).trans link⟩ (.done _)

theorem add_effect {s after : RAMMachine} (lhs rhs dst : regidx) (x y : Address)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (written : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [written]
  rfl

theorem source6 {s : RAMMachine} {v : Address} (h : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem source10 {s : RAMMachine} {v : Address} (h : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem source11 {s : RAMMachine} {v : Address} (h : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem source12 {s : RAMMachine} {v : Address} (h : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem source31 {s : RAMMachine} {v : Address} (h : s.regs.get? .x31 = some v) :
    (rX_bits (r 31)).run s = .ok v s := by
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

set_option maxHeartbeats 1500000 in
theorem enter_arguments {mapping : LinuxMapping} {base state offset mode : Address}
    {footprint : Nat → Prop}
    (q : RAMMachine) (pc : q.regs.get? .PC = some (address base 0))
    (stateReg : q.regs.get? .x10 = some state)
    (offsetReg : q.regs.get? .x11 = some offset)
    (modeReg : q.regs.get? .x12 = some mode)
    (fetch : ∀ m off, BodyFrame footprint q m → off ∈ sites → SiteGrant mapping m base off)
    (readOffset : ∀ m, BodyFrame footprint q m → ReadGrant allow mapping m offset 8)
    (readMode : ∀ m, BodyFrame footprint q m → ReadGrant allow mapping m mode 8) :
    ∃ t, ExactSteps allow base 3 q t ∧ t.mem = q.mem ∧ BodyFrame footprint q t ∧
      t.regs.get? .PC = some (address base 6) ∧
      t.regs.get? .x11 = some (state + mappedBytes mapping offset 8) ∧
      t.regs.get? .x12 = some (mappedBytes mapping mode 8) ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x11 → reg ≠ .x12 →
        t.regs.get? reg = q.regs.get? reg) := by
  let q0 := staged base q 0
  let offValue := mappedBytes mapping offset 8
  let q1 := advanced base (put q0 .x11 offValue) 0
  let q2 := staged base q1 2
  let conn := offValue + state
  let q3 := advanced base (put q2 .x11 conn) 2
  let q4 := staged base q3 4
  let modeValue := mappedBytes mapping mode 8
  let q5 := advanced base (put q4 .x12 modeValue) 4
  have frame0 : BodyFrame footprint q q0 := bodyFrame_put _ _ _ _ (by simp [ScratchRegister])
  have frame1 : BodyFrame footprint q q1 := bodyFrame_trans
    (bodyFrame_trans frame0 (bodyFrame_put _ _ _ _ (by simp [ScratchRegister])))
    (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame2 : BodyFrame footprint q q2 :=
    bodyFrame_trans frame1 (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame3 : BodyFrame footprint q q3 := bodyFrame_trans
    (bodyFrame_trans frame2 (bodyFrame_put _ _ _ _ (by simp [ScratchRegister])))
    (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame4 : BodyFrame footprint q q4 :=
    bodyFrame_trans frame3 (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have frame5 : BodyFrame footprint q q5 := bodyFrame_trans
    (bodyFrame_trans frame4 (bodyFrame_put _ _ _ _ (by simp [ScratchRegister])))
    (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have readOff : (rX_bits (r 11)).run q0 = .ok offset q0 := by
    have h : q0.regs.get? .x11 = some offset := by
      unfold q0 staged
      rwa [read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]
  have first : ExactSteps allow base 1 q q1 := by
    apply retire_linear (by decide : 0 ∈ sites) pc (fetch q 0 (bodyFrame_refl _ _) (by decide)) (link := by
      simp only [q0, staged, linkAfterPut (by decide : Register.x11 ≠ .x1),
        linkAfterPut (by decide : Register.nextPC ≠ .x1)])
    · change (execute_LOAD 0 (r 11) (r 11) false 8).run q0 =
        .ok (.Retire_Success ()) (put q0 .x11 offValue)
      have addr : offset + sign_extend (m := 64) (0#12) = offset := by
        change offset + (0 : Address) = offset
        exact BitVec.add_zero _
      refine load_word_effect (imm := 0#12) readOff (addr.symm ▸ readOffset q0 frame0) ?_
      rw [addr]
      rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)
    · rfl
    · simp only [outputAfterPut (by decide : Register.x11 ≠ .x13), q0, q2, q4, staged,
        outputAfterPut (by decide : Register.nextPC ≠ .x13)]
    · apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 0) (imm := 0) (dst := r 11) (unsigned := false) (width := 8) (by rfl) (source11 offsetReg)
      have zero : offset + (sign_extend (0 : BitVec 12) : Address) = offset := by
        change _ + (0 : Address) = _
        exact BitVec.add_zero _
      rw [zero]
      exact (readOffset q0 frame0)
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
  have middle : ExactSteps allow base 1 q1 q3 := by
    apply retire_linear (by decide : 2 ∈ sites) q1pc (fetch q1 2 frame1 (by decide)) (link := by
      simp only [q2, staged, linkAfterPut (by decide : Register.x11 ≠ .x1),
        linkAfterPut (by decide : Register.nextPC ≠ .x1)])
    · exact add_effect _ _ _ _ _ readValue readState rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)
    · rfl
    · simp only [outputAfterPut (by decide : Register.x11 ≠ .x13), q0, q2, q4, staged,
        outputAfterPut (by decide : Register.nextPC ≠ .x13)]
    · exact readAtNone rfl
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
  have last : ExactSteps allow base 1 q3 q5 := by
    apply retire_linear (by decide : 4 ∈ sites) q3pc (fetch q3 4 frame3 (by decide)) (link := by
      simp only [q4, staged, linkAfterPut (by decide : Register.x12 ≠ .x1),
        linkAfterPut (by decide : Register.nextPC ≠ .x1)])
    · change (execute_LOAD 0 (r 12) (r 12) false 8).run q4 =
        .ok (.Retire_Success ()) (put q4 .x12 modeValue)
      have addr : mode + sign_extend (m := 64) (0#12) = mode := by
        change mode + (0 : Address) = mode
        exact BitVec.add_zero _
      refine load_word_effect (imm := 0#12) readModeArg (addr.symm ▸ readMode q4 frame4) ?_
      rw [addr]
      rfl
    · exact read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)
    · rfl
    · simp only [outputAfterPut (by decide : Register.x12 ≠ .x13), q0, q2, q4, staged,
        outputAfterPut (by decide : Register.nextPC ≠ .x13)]
    · have source : q3.regs.get? .x12 = some mode := by
        unfold q3 advanced q2 staged q1 advanced q0 staged
        simp only [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
          read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),
          read_put_other _ _ _ _ (by decide : Register.x12 ≠ .x11)]
        exact modeReg
      apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 4) (imm := 0) (dst := r 12) (unsigned := false) (width := 8) (by rfl) (source12 source)
      have zero : mode + (sign_extend (0 : BitVec 12) : Address) = mode := by
        change _ + (0 : Address) = _
        exact BitVec.add_zero _
      rw [zero]
      exact (readMode q4 frame4)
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
  refine ⟨q5, (first.append middle).append last, rfl, frame5, q5pc, ?_, q5mode, ?_⟩
  · simpa only [conn, offValue, BitVec.add_comm] using q5conn
  · intro reg hp hn h11 h12
    simp only [q5, q4, q3, q2, q1, q0, advanced, staged,
      read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn,
      read_put_other _ _ _ _ h11, read_put_other _ _ _ _ h12]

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
    ExactSteps allow base 1 s (routed base s off target take) := by
  have jumpAddr : address base off + sign_extend (m := 64) imm = address base target := by
    simp only [address, BitVec.add_assoc, delta]
  have stagedPC : (staged base s off).regs.get? .PC = some (address base off) := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)]
  have effect := branch_effect (staged base s off) (address base off) imm lhs rhs x y stagedPC left right
    (jumpAddr.symm ▸ targetAligned) atStage.compressed op supported
  rw [jumpAddr, compared] at effect
  cases take
  · unfold routed
    apply retire_linear site pc current (flow := ?_)
    · unfold executeSite
      rw [instruction]
      exact effect
    · rfl
    · rfl
    · exact outputAfterPut (by decide) _ _
    · apply readAtNone
      simp only [Quic.Expected.AppPending.RISCV64.observed, instruction]
    · simpa only [FlowReady, instruction] using And.intro atStage.compressed (jumpAddr.symm ▸ targetAligned)
  · obtain ⟨setting, zmmul⟩ := current.zmmul
    have branchResult : (executeSite (instructionAt off)).run (staged base s off) =
        .ok (.Retire_Success ()) (put (staged base s off) .nextPC (address base target)) := by
      unfold executeSite
      rw [instruction]
      exact effect
    exact .next site pc (retire_site site pc current.aligned current.fetched current.compressed current.landing
      current.multiply zmmul branchResult (read_put _ _ _)) rfl (by
      simp only [routed, if_true, staged, outputAfterPut (by decide : Register.PC ≠ .x13),
        outputAfterPut (by decide : Register.nextPC ≠ .x13)]) (by
          apply readAtNone
          simp only [Quic.Expected.AppPending.RISCV64.observed, instruction])
      ⟨⟨_, _, branchResult, read_put _ _ _, rfl⟩, by
        simpa only [FlowReady, instruction] using
          And.intro atStage.compressed (jumpAddr.symm ▸ targetAligned), by
            simp only [routed, if_true, staged, linkAfterPut (by decide : Register.PC ≠ .x1),
              linkAfterPut (by decide : Register.nextPC ≠ .x1)]⟩ (.done _)

theorem andi_effect {s after : RAMMachine} (imm : BitVec 12) (src dst : regidx)
    (v : Address) (source : (rX_bits src).run s = .ok v s)
    (written : (wX_bits dst (v &&& sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ANDI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [written]
  rfl

theorem addi_effect {s after : RAMMachine} (imm : BitVec 12) (src dst : regidx)
    (v : Address) (source : (rX_bits src).run s = .ok v s)
    (written : (wX_bits dst (v + sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [written]
  rfl

theorem and_effect {s after : RAMMachine} (lhs rhs dst : regidx) (x y : Address)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (written : (wX_bits dst (x &&& y)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst .AND).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [written]
  rfl

def instructionWidth (off : Nat) : Nat := if isRVC (half off) then 2 else 4

theorem linear_pc (base : Address) (after : RAMMachine) (off : Nat) :
    (advanced base after off).regs.get? .PC = some (address base (off + instructionWidth off)) := by
  have nextAddr : address base off + BitVec.ofNat 64 (instructionWidth off) =
      address base (off + instructionWidth off) := by
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  unfold advanced
  rw [← nextAddr]
  cases h : isRVC (half off) <;> simp only [instructionWidth, h, Bool.false_eq_true, if_false, if_true] <;>
    exact read_put _ _ _

theorem routed_pc (base : Address) (s : RAMMachine) (off target : Nat) (take : Bool) :
    (routed base s off target take).regs.get? .PC =
      some (address base (if take then target else off + instructionWidth off)) := by
  cases take
  · exact linear_pc _ _ _
  · exact read_put _ _ _

theorem routed_frame (footprint : Nat → Prop) (base : Address) (s : RAMMachine)
    (off target : Nat) (take : Bool) :
    BodyFrame footprint s (routed base s off target take) := by
  have stagedFrame : BodyFrame footprint s (staged base s off) :=
    bodyFrame_put _ _ _ _ (by simp [ScratchRegister])
  cases take
  · exact bodyFrame_trans stagedFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  · exact bodyFrame_trans
      (bodyFrame_trans stagedFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister])))
      (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))

theorem routed_reg (base : Address) (s : RAMMachine) (off target : Nat) (take : Bool)
    (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) :
    (routed base s off target take).regs.get? reg = s.regs.get? reg := by
  cases take <;> simp only [routed, Bool.false_eq_true, if_false, if_true, advanced, staged,
    read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn]

theorem routed_mem (base : Address) (s : RAMMachine) (off target : Nat) (take : Bool) :
    (routed base s off target take).mem = s.mem := by
  cases take <;> rfl

/-- After resolving the two pointer arguments, the compressed mode branch
takes the control-only prefix for a zero word and the establish gate otherwise. -/
theorem select_mode {mapping : LinuxMapping} {base mode : Address} {s : RAMMachine}
    (pc : s.regs.get? .PC = some (address base 6))
    (modeReg : s.regs.get? .x12 = some mode)
    (current : SiteGrant mapping s base 6) (atStage : SiteGrant mapping (staged base s 6) base 6)
    (targetAligned : Sail.BitVec.access (address base 32) 0 = 0#1) :
    ∃ t, ExactSteps allow base 1 s t ∧ t.regs.get? .PC = some (address base (if mode = 0 then 32 else 8)) ∧
      t.mem = s.mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → t.regs.get? reg = s.regs.get? reg) := by
  let take := mode == 0
  let t := routed base s 6 32 take
  have atMode : (staged base s 6).regs.get? .x12 = some mode := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)]
  have source : (rX_bits (r 12)).run (staged base s 6) = .ok mode (staged base s 6) := by
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atMode]
  have ran : ExactSteps allow base 1 s t :=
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

structure PrefixPlatform (allow : ReadPolicy) (mapping : LinuxMapping) (footprint : Nat → Prop)
    (base : Address) (entry : RAMMachine) : Prop where
  fetch : ∀ s, BodyFrame footprint entry s → ∀ off, off ∈ sites → SiteGrant mapping s base off

def linearWrite (base : Address) (s : RAMMachine) (off : Nat) (reg : Register)
    (v : RegisterType reg) : RAMMachine :=
  advanced base (put (staged base s off) reg v) off

theorem linearWrite_reg (base : Address) (s : RAMMachine) (off : Nat)
    (reg dest : Register) (v : RegisterType dest)
    (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (hd : reg ≠ dest) :
    (linearWrite base s off dest v).regs.get? reg = s.regs.get? reg := by
  simp only [linearWrite, advanced, staged, read_put_other _ _ _ _ hp,
    read_put_other _ _ _ _ hn, read_put_other _ _ _ _ hd]

theorem linearWrite_value (base : Address) (s : RAMMachine) (off : Nat)
    (reg : Register) (v : RegisterType reg) (hp : reg ≠ .PC) :
    (linearWrite base s off reg v).regs.get? reg = some v := by
  unfold linearWrite advanced
  rw [read_put_other _ _ _ _ hp]
  exact read_put _ _ _

theorem prefixLinear {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off : Nat}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (site : off ∈ sites) (pc : s.regs.get? .PC = some (address base off))
    (dest : Register) (data : RegisterType dest) (scratch : ScratchRegister dest ∨ dest = .x31)
    (notNext : dest ≠ .nextPC) (notOutput : dest ≠ .x13)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) (put (staged base s off) dest data))
    (read : ReadAt allow base off s := by exact readAtNone rfl)
    (flow : FlowReady base off s (linearWrite base s off dest data) := by trivial) :
    let t := linearWrite base s off dest data
    ExactSteps allow base 1 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (off + instructionWidth off)) := by
  have stagedFrame : BodyFrame footprint s (staged base s off) :=
    bodyFrame_put _ _ _ _ (by simp [ScratchRegister])
  have d : dest ≠ .x1 := by
    intro eq
    subst dest
    simp [ScratchRegister] at scratch
  have ran := retire_linear site pc (platform.fetch _ frame _ site) effect
    (read_put_other _ _ _ _ (Ne.symm notNext)) rfl (by
      rw [outputAfterPut notOutput, staged, outputAfterPut (by decide)]) read flow (by
      rw [linkAfterPut d, staged, linkAfterPut (by decide)])
  have nextFrame : BodyFrame footprint entry (linearWrite base s off dest data) := bodyFrame_trans
    (bodyFrame_trans (bodyFrame_trans frame stagedFrame) (bodyFrame_put _ _ _ _ scratch))
    (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  exact ⟨ran, nextFrame, linear_pc _ _ _⟩

theorem prefixBranch {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off target : Nat}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (site : off ∈ sites) (targetSite : target ∈ sites) (pc : s.regs.get? .PC = some (address base off))
    (imm : BitVec 13) (lhs rhs : regidx) (x y : Address) (op : bop) (take : Bool)
    (instruction : expand (instructionAt off) = .BTYPE (imm, rhs, lhs, op))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (left : (rX_bits lhs).run (staged base s off) = .ok x (staged base s off))
    (right : (rX_bits rhs).run (staged base s off) = .ok y (staged base s off))
    (compared : branchCond x y op = take) :
    let t := routed base s off target take
    ExactSteps allow base 1 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if take then target else off + instructionWidth off)) := by
  have stagedFrame : BodyFrame footprint entry (staged base s off) :=
    bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  exact ⟨retire_branch site pc (platform.fetch _ frame _ site) (platform.fetch _ stagedFrame _ site)
      (platform.fetch _ frame _ targetSite).aligned imm lhs rhs x y op take
      instruction supported delta left right compared,
    bodyFrame_trans frame (routed_frame _ _ _ _ _ _), routed_pc _ _ _ _ _⟩

theorem stage_read5 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x5 = some v) : (rX_bits (r 5)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x5 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read6 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x6 = some v) : (rX_bits (r 6)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x6 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read11 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x11 = some v) : (rX_bits (r 11)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x11 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read14 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x14 = some v) : (rX_bits (r 14)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x14 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read31 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x31 = some v) : (rX_bits (r 31)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x31 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x31 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read17 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x17 = some v) : (rX_bits (r 17)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x17 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x17 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read16 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x16 = some v) : (rX_bits (r 16)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x16 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x16 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read15 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x15 = some v) : (rX_bits (r 15)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x15 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x15 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read12 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x12 = some v) : (rX_bits (r 12)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x12 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read10 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x10 = some v) : (rX_bits (r 10)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x10 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

theorem stage_read7 {base : Address} {s : RAMMachine} {off : Nat} {v : Address}
    (h : s.regs.get? .x7 = some v) : (rX_bits (r 7)).run (staged base s off) =
      .ok v (staged base s off) := by
  have atReg : (staged base s off).regs.get? .x7 = some v := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x7 ≠ .nextPC)]
  simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atReg]

/-- The strict-mode connection-state gate bypasses Application availability
unless the state word equals the established value. -/
theorem gate_connection_state {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 8))
    (connReg : s.regs.get? .x11 = some conn)
    (readState : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 8) 8) :
    let stateWord := mappedBytes mapping (conn + 8) 8
    ∃ t, ExactSteps allow base 3 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if stateWord ≠ 2 then 262 else 18)) ∧
      t.mem = s.mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 →
        t.regs.get? reg = s.regs.get? reg) := by
  intro stateWord
  have atStage : BodyFrame footprint entry (staged base s 8) :=
    bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have readEffect : (executeSite (instructionAt 8)).run (staged base s 8) =
      .ok (.Retire_Success ()) (put (staged base s 8) .x5 stateWord) := by
    change (execute_LOAD 8 (r 11) (r 5) false 8).run (staged base s 8) = _
    have grant : ReadGrant allow mapping (staged base s 8) (conn + sign_extend (m := 64) (8#12)) 8 :=
      readState _ atStage
    exact load_word_effect (imm := 8#12) (stage_read11 connReg) grant rfl
  obtain ⟨readRan, readFrame, readPC⟩ := prefixLinear platform frame (by decide) pc .x5 stateWord
    (by simp [ScratchRegister]) (by decide) (by decide) readEffect
    (readAtLoad rfl (source11 connReg) (readState _ atStage))
  let u := linearWrite base s 8 .x5 stateWord
  have liEffect : (executeSite (instructionAt 12)).run (staged base u 12) =
      .ok (.Retire_Success ()) (put (staged base u 12) .x6 2) := rfl
  obtain ⟨liRan, liFrame, liPC⟩ := prefixLinear platform readFrame (off := 12) (by decide) readPC
    .x6 2 (by simp [ScratchRegister]) (by decide) (by decide) liEffect
  let v := linearWrite base u 12 .x6 2
  have lhs : v.regs.get? .x5 = some stateWord :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  have rhs : v.regs.get? .x6 = some 2 := linearWrite_value _ _ _ _ _ (by decide)
  let take := stateWord != 2
  obtain ⟨branchRan, branchFrame, branchPC⟩ :=
    prefixBranch platform liFrame (off := 14) (target := 262) (by decide) (by decide) liPC
      248 (r 5) (r 6) stateWord 2 .BNE take rfl (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (stage_read5 lhs) (stage_read6 rhs) rfl
  refine ⟨_, (readRan.append liRan).append branchRan, branchFrame, ?_, ?_, ?_⟩
  · by_cases different : stateWord ≠ 2
    · have eqTake : take = true := bne_iff_ne.mpr different
      simpa only [eqTake, if_pos different, if_true] using branchPC
    · have same : stateWord = 2 := Classical.not_not.mp different
      have eqTake : take = false := bne_eq_false_iff_eq.mpr same
      simpa only [eqTake, if_neg different, Bool.false_eq_true, if_false] using branchPC
  · exact routed_mem _ _ _ _ _
  · intro reg hp hn h5 h6
    exact (routed_reg _ _ _ _ _ _ hp hn).trans
      ((linearWrite_reg _ _ _ _ _ _ hp hn h6).trans (linearWrite_reg _ _ _ _ _ _ hp hn h5))

/-- The Application traffic-key flags require an installed transmit key
and a still-present Application space. -/
theorem gate_application_flags {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 18))
    (connReg : s.regs.get? .x11 = some conn)
    (readFlags : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 1336) 8) :
    let flagWord := mappedBytes mapping (conn + 1336) 8
    ∃ t, ExactSteps allow base 4 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if flagWord &&& 6 ≠ 2 then 262 else 32)) ∧
      t.mem = s.mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 →
        t.regs.get? reg = s.regs.get? reg) := by
  intro flagWord
  have atStage : BodyFrame footprint entry (staged base s 18) :=
    bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have readEffect : (executeSite (instructionAt 18)).run (staged base s 18) =
      .ok (.Retire_Success ()) (put (staged base s 18) .x5 flagWord) := by
    change (execute_LOAD 1336 (r 11) (r 5) false 8).run (staged base s 18) = _
    have grant : ReadGrant allow mapping (staged base s 18) (conn + sign_extend (m := 64) (1336#12)) 8 :=
      readFlags _ atStage
    exact load_word_effect (imm := 1336#12) (stage_read11 connReg) grant rfl
  obtain ⟨readRan, readFrame, readPC⟩ := prefixLinear platform frame (by decide) pc .x5 flagWord
    (by simp [ScratchRegister]) (by decide) (by decide) readEffect
    (readAtLoad rfl (source11 connReg) (readFlags _ atStage))
  let u := linearWrite base s 18 .x5 flagWord
  let masked := flagWord &&& 6
  have maskEffect : (executeSite (instructionAt 22)).run (staged base u 22) =
      .ok (.Retire_Success ()) (put (staged base u 22) .x5 masked) := by
    change (execute_ITYPE 6 (r 5) (r 5) .ANDI).run (staged base u 22) = _
    have flags : u.regs.get? .x5 = some flagWord := linearWrite_value _ _ _ _ _ (by decide)
    exact andi_effect 6 (r 5) (r 5) flagWord (stage_read5 flags) rfl
  obtain ⟨maskRan, maskFrame, maskPC⟩ := prefixLinear platform readFrame (off := 22) (by decide) readPC
    .x5 masked (by simp [ScratchRegister]) (by decide) (by decide) maskEffect
  let v := linearWrite base u 22 .x5 masked
  have liEffect : (executeSite (instructionAt 26)).run (staged base v 26) =
      .ok (.Retire_Success ()) (put (staged base v 26) .x6 2) := rfl
  obtain ⟨liRan, liFrame, liPC⟩ := prefixLinear platform maskFrame (off := 26) (by decide) maskPC
    .x6 2 (by simp [ScratchRegister]) (by decide) (by decide) liEffect
  let w := linearWrite base v 26 .x6 2
  have lhs : w.regs.get? .x5 = some masked :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  have rhs : w.regs.get? .x6 = some 2 := linearWrite_value _ _ _ _ _ (by decide)
  let take := masked != 2
  obtain ⟨branchRan, branchFrame, branchPC⟩ :=
    prefixBranch platform liFrame (off := 28) (target := 262) (by decide) (by decide) liPC
      234 (r 5) (r 6) masked 2 .BNE take rfl (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (stage_read5 lhs) (stage_read6 rhs) rfl
  refine ⟨_, ((readRan.append maskRan).append liRan).append branchRan, branchFrame, ?_, ?_, ?_⟩
  · change (routed base w 28 262 take).regs.get? .PC =
      some (address base (if masked ≠ 2 then 262 else 32))
    by_cases different : masked ≠ 2
    · have eqTake : take = true := bne_iff_ne.mpr different
      simpa only [eqTake, if_pos different, if_true] using branchPC
    · have same : masked = 2 := Classical.not_not.mp different
      have eqTake : take = false := bne_eq_false_iff_eq.mpr same
      simpa only [eqTake, if_neg different, Bool.false_eq_true, if_false] using branchPC
  · exact routed_mem _ _ _ _ _
  · intro reg hp hn h5 h6
    exact (routed_reg _ _ _ _ _ _ hp hn).trans ((linearWrite_reg _ _ _ _ _ _ hp hn h6).trans
      ((linearWrite_reg _ _ _ _ _ _ hp hn h5).trans (linearWrite_reg _ _ _ _ _ _ hp hn h5)))

/-- Strict-mode gating reaches the control checks exactly when both transport
conditions hold. It reads the key-availability flags only after the state gate. -/
theorem strict_gate {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 8))
    (connReg : s.regs.get? .x11 = some conn)
    (readState : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 8) 8)
    (readKeys : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 1336) 8) :
    let active := mappedBytes mapping (conn + 8) 8 = 2
    let valid := mappedBytes mapping (conn + 1336) 8 &&& 6 = 2
    ∃ count t, ExactSteps allow base count s t ∧ count ≤ 7 ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if active ∧ valid then 32 else 262)) ∧
      t.mem = s.mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 →
        t.regs.get? reg = s.regs.get? reg) := by
  intro active valid
  obtain ⟨q, ran, retained, next, same, regs⟩ :=
    gate_connection_state platform frame pc connReg readState
  change q.regs.get? .PC = some (address base (if ¬active then 262 else 18)) at next
  by_cases available : active
  · rw [if_neg (not_not_intro available)] at next
    have qConn : q.regs.get? .x11 = some conn :=
      (regs _ (by decide) (by decide) (by decide) (by decide)).trans connReg
    obtain ⟨t, rest, lastFrame, controlPC, mem, lastRegs⟩ :=
      gate_application_flags platform retained next qConn readKeys
    change t.regs.get? .PC = some (address base (if ¬valid then 262 else 32)) at controlPC
    refine ⟨7, t, ran.append rest, by decide, lastFrame, ?_, mem.trans same, ?_⟩
    · by_cases usable : valid <;> simpa [available, usable] using controlPC
    · intro reg hp hn h5 h6
      exact (lastRegs reg hp hn h5 h6).trans (regs reg hp hn h5 h6)
  · exact ⟨3, q, ran, by decide, retained, by simpa [available] using next, same, regs⟩

/-- The common prefix recognizes queued connection control frames by testing
the encoded send mask and the retire-connection-ID sentinel. -/
theorem control_gate {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 32))
    (connReg : s.regs.get? .x11 = some conn)
    (readFlags : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 72) 8)
    (readRetire : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 224) 8) :
    let pending := mappedBytes mapping (conn + 72) 8 &&& 0x61c0 ≠ 0 ∨
      mappedBytes mapping (conn + 224) 8 ≠ -1
    ∃ count t, ExactSteps allow base count s t ∧ count ≤ 8 ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if pending then 252 else 60)) ∧
      t.mem = s.mem ∧ (¬pending → t.regs.get? .x14 = some (-1)) ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x14 →
        t.regs.get? reg = s.regs.get? reg) := by
  intro pending
  let flags := mappedBytes mapping (conn + 72) 8
  let masked := flags &&& 0x61c0
  have flagsAt : BodyFrame footprint entry (staged base s 32) :=
    bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have flagsEffect : (executeSite (instructionAt 32)).run (staged base s 32) =
      .ok (.Retire_Success ()) (put (staged base s 32) .x5 flags) := by
    change (execute_LOAD 72 (r 11) (r 5) false 8).run (staged base s 32) = _
    have grant : ReadGrant allow mapping (staged base s 32) (conn + sign_extend (m := 64) (72#12)) 8 :=
      readFlags _ flagsAt
    exact load_word_effect (imm := 72#12) (stage_read11 connReg) grant rfl
  obtain ⟨readRan, readFrame, readPC⟩ := prefixLinear platform frame (by decide) pc
    .x5 flags (by simp [ScratchRegister]) (by decide) (by decide) flagsEffect
    (readAtLoad rfl (source11 (connReg)) (readFlags _ flagsAt))
  let u := linearWrite base s 32 .x5 flags
  have upperEffect : (executeSite (instructionAt 36)).run (staged base u 36) =
      .ok (.Retire_Success ()) (put (staged base u 36) .x6 0x6000) := rfl
  obtain ⟨upperRan, upperFrame, upperPC⟩ := prefixLinear platform readFrame (off := 36)
    (by decide) readPC .x6 0x6000 (by simp [ScratchRegister]) (by decide) (by decide) upperEffect
  let v := linearWrite base u 36 .x6 0x6000
  have addEffect : (executeSite (instructionAt 38)).run (staged base v 38) =
      .ok (.Retire_Success ()) (put (staged base v 38) .x6 0x61c0) := by
    change (execute_ITYPE 448 (r 6) (r 6) .ADDI).run (staged base v 38) = _
    exact addi_effect 448 (r 6) (r 6) 0x6000
      (stage_read6 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  obtain ⟨addRan, addFrame, addPC⟩ := prefixLinear platform upperFrame (off := 38)
    (by decide) upperPC .x6 0x61c0 (by simp [ScratchRegister]) (by decide) (by decide) addEffect
  let w := linearWrite base v 38 .x6 0x61c0
  have maskEffect : (executeSite (instructionAt 42)).run (staged base w 42) =
      .ok (.Retire_Success ()) (put (staged base w 42) .x5 masked) := by
    change (execute_RTYPE (r 6) (r 5) (r 5) .AND).run (staged base w 42) = _
    have data : w.regs.get? .x5 = some flags :=
      (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (linearWrite_value _ _ _ _ _ (by decide)))
    exact and_effect _ _ _ flags 0x61c0 (stage_read5 data)
      (stage_read6 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  obtain ⟨maskRan, maskFrame, maskPC⟩ := prefixLinear platform addFrame (off := 42) (by decide) addPC
    .x5 masked (by simp [ScratchRegister]) (by decide) (by decide) maskEffect
  let x := linearWrite base w 42 .x5 masked
  let take := masked != 0
  obtain ⟨branchRan, branchFrame, branchPC⟩ :=
    prefixBranch platform maskFrame (off := 46) (target := 252) (by decide) (by decide) maskPC
      206 (r 5) (r 0) masked 0 .BNE take rfl (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (stage_read5 (linearWrite_value _ _ _ _ _ (by decide))) rfl rfl
  let q := routed base x 46 252 take
  have scannedFlags := (((readRan.append upperRan).append addRan).append maskRan).append branchRan
  have qMem : q.mem = s.mem := routed_mem _ _ _ _ _
  have qReg (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (h5 : reg ≠ .x5)
      (h6 : reg ≠ .x6) : q.regs.get? reg = s.regs.get? reg :=
    (routed_reg _ _ _ _ _ _ hp hn).trans ((linearWrite_reg _ _ _ _ _ _ hp hn h5).trans
      ((linearWrite_reg _ _ _ _ _ _ hp hn h6).trans
        ((linearWrite_reg _ _ _ _ _ _ hp hn h6).trans (linearWrite_reg _ _ _ _ _ _ hp hn h5))))
  by_cases hasFlags : masked ≠ 0
  · have eqTake : take = true := bne_iff_ne.mpr hasFlags
    have decision : pending := Or.inl hasFlags
    exact ⟨5, q, scannedFlags, by decide, branchFrame,
      by simpa only [q, eqTake, if_pos decision, if_true] using branchPC, qMem,
      fun none => (none decision).elim,
      fun reg hp hn h5 h6 _ => qReg reg hp hn h5 h6⟩
  have eqTake : take = false := bne_eq_false_iff_eq.mpr (Classical.not_not.mp hasFlags)
  have atRetire : q.regs.get? .PC = some (address base 50) := by
    simpa only [q, eqTake, Bool.false_eq_true, if_false] using branchPC
  have retireAt : BodyFrame footprint entry (staged base q 50) :=
    bodyFrame_trans branchFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  let retire := mappedBytes mapping (conn + 224) 8
  have retireEffect : (executeSite (instructionAt 50)).run (staged base q 50) =
      .ok (.Retire_Success ()) (put (staged base q 50) .x5 retire) := by
    change (execute_LOAD 224 (r 11) (r 5) false 8).run (staged base q 50) = _
    have grant : ReadGrant allow mapping (staged base q 50) (conn + sign_extend (m := 64) (224#12)) 8 :=
      readRetire _ retireAt
    have ptr := (qReg .x11 (by decide) (by decide) (by decide) (by decide)).trans connReg
    exact load_word_effect (imm := 224#12) (stage_read11 ptr) grant rfl
  obtain ⟨retireRan, retireFrame, retirePC⟩ := prefixLinear platform branchFrame (by decide) atRetire
    .x5 retire (by simp [ScratchRegister]) (by decide) (by decide) retireEffect
    (readAtLoad rfl (source11 ((qReg .x11 (by decide) (by decide) (by decide) (by decide)).trans connReg)) (readRetire _ retireAt))
  let y := linearWrite base q 50 .x5 retire
  have sentinelEffect : (executeSite (instructionAt 54)).run (staged base y 54) =
      .ok (.Retire_Success ()) (put (staged base y 54) .x14 (-1)) := rfl
  obtain ⟨sentinelRan, sentinelFrame, sentinelPC⟩ := prefixLinear platform retireFrame
    (off := 54) (by decide) retirePC .x14 (-1) (by simp [ScratchRegister]) (by decide) (by decide) sentinelEffect
  let z := linearWrite base y 54 .x14 (-1)
  have lhs : z.regs.get? .x5 = some retire :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  let takeRetire := retire != -1
  obtain ⟨lastRan, lastFrame, lastPC⟩ :=
    prefixBranch platform sentinelFrame (off := 56) (target := 252) (by decide) (by decide) sentinelPC
      196 (r 5) (r 14) retire (-1) .BNE takeRetire rfl (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (stage_read5 lhs) (stage_read14 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  refine ⟨8, _, ((scannedFlags.append retireRan).append sentinelRan).append lastRan, by decide,
    lastFrame, ?_, (routed_mem _ _ _ _ _).trans qMem, ?_, ?_⟩
  · have decision : pending ↔ retire ≠ -1 := or_iff_right hasFlags
    by_cases h : retire ≠ -1
    · have took : takeRetire = true := bne_iff_ne.mpr h
      simpa only [took, if_pos (decision.mpr h), if_true] using lastPC
    · have skipped : takeRetire = false := bne_eq_false_iff_eq.mpr (Classical.not_not.mp h)
      have noPending : ¬pending := fun p => h (decision.mp p)
      simpa only [skipped, if_neg noPending, Bool.false_eq_true, if_false] using lastPC
  · intro _
    exact (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  · intro reg hp hn h5 h6 h14
    exact (routed_reg _ _ _ _ _ _ hp hn).trans ((linearWrite_reg _ _ _ _ _ _ hp hn h14).trans
      ((linearWrite_reg _ _ _ _ _ _ hp hn h5).trans (qReg reg hp hn h5 h6)))

/-- Resolve the stream-table base and the connection's first slot edge.
The linked RV64 image forms the positive 2184-byte displacement in x31. -/
theorem setup_scan {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn state : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 60))
    (connReg : s.regs.get? .x11 = some conn) (stateReg : s.regs.get? .x10 = some state)
    (readTable : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (state + 928) 8)
    (readFirst : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (conn + 2184) 8) :
    let table := state + mappedBytes mapping (state + 928) 8
    let first := mappedBytes mapping (conn + 2184) 8
    ∃ t, ExactSteps allow base 5 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base 78) ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some table ∧ t.regs.get? .x5 = some first ∧
      t.regs.get? .x15 = some 352 ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x10 →
        reg ≠ .x15 → reg ≠ .x31 → t.regs.get? reg = s.regs.get? reg) := by
  intro table first
  let tableDelta := mappedBytes mapping (state + 928) 8
  have tableStage : BodyFrame footprint entry (staged base s 60) :=
    bodyFrame_trans frame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have tableEffect : (executeSite (instructionAt 60)).run (staged base s 60) =
      .ok (.Retire_Success ()) (put (staged base s 60) .x5 tableDelta) := by
    change (execute_LOAD 928 (r 10) (r 5) false 8).run (staged base s 60) = _
    have grant : ReadGrant allow mapping (staged base s 60) (state + sign_extend (m := 64) (928#12)) 8 :=
      readTable _ tableStage
    exact load_word_effect (imm := 928#12) (stage_read10 stateReg) grant rfl
  obtain ⟨tableRan, tableFrame, tablePC⟩ := prefixLinear platform frame (by decide) pc
    .x5 tableDelta (by simp [ScratchRegister]) (by decide) (by decide) tableEffect
    (readAtLoad rfl (source10 (stateReg)) (readTable _ tableStage))
  let t0 := linearWrite base s 60 .x5 tableDelta
  have baseEffect : (executeSite (instructionAt 64)).run (staged base t0 64) =
      .ok (.Retire_Success ()) (put (staged base t0 64) .x10 table) := by
    change (execute_RTYPE (r 5) (r 10) (r 10) .ADD).run (staged base t0 64) = _
    have original : t0.regs.get? .x10 = some state := (linearWrite_reg _ _ _ _ _ _ (by decide : Register.x10 ≠ .PC)
      (by decide) (by decide : Register.x10 ≠ .x5)).trans stateReg
    exact add_effect _ _ _ state tableDelta (stage_read10 original)
      (stage_read5 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  obtain ⟨baseRan, baseFrame, basePC⟩ := prefixLinear platform tableFrame (off := 64)
    (by decide) tablePC .x10 table (by simp [ScratchRegister]) (by decide) (by decide) baseEffect
  let t1 := linearWrite base t0 64 .x10 table
  let large := conn + (2047 : Address)
  have offsetEffect : (executeSite (instructionAt 66)).run (staged base t1 66) =
      .ok (.Retire_Success ()) (put (staged base t1 66) .x31 large) := by
    change (execute_ITYPE 2047 (r 11) (r 31) .ADDI).run (staged base t1 66) = _
    have ptr : t1.regs.get? .x11 = some conn :=
      (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans connReg)
    exact addi_effect 2047 (r 11) (r 31) conn (stage_read11 ptr) rfl
  obtain ⟨offsetRan, offsetFrame, offsetPC⟩ := prefixLinear platform baseFrame (off := 66)
    (by decide) basePC .x31 large (Or.inr rfl) (by decide) (by decide) offsetEffect
  let t2 := linearWrite base t1 66 .x31 large
  have firstStage : BodyFrame footprint entry (staged base t2 70) :=
    bodyFrame_trans offsetFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  have firstEffect : (executeSite (instructionAt 70)).run (staged base t2 70) =
      .ok (.Retire_Success ()) (put (staged base t2 70) .x5 first) := by
    change (execute_LOAD 137 (r 31) (r 5) false 8).run (staged base t2 70) = _
    have addr : large + sign_extend (m := 64) (137#12) = conn + 2184 := by
      change (conn + 2047) + 137 = conn + 2184
      rw [BitVec.add_assoc]
      rfl
    refine load_word_effect (imm := 137#12) (stage_read31 (linearWrite_value _ _ _ _ _ (by decide)))
      (addr.symm ▸ readFirst _ firstStage) ?_
    rw [addr]
    rfl
  obtain ⟨firstRan, firstFrame, firstPC⟩ := prefixLinear platform offsetFrame (off := 70)
    (by decide) offsetPC .x5 first (by simp [ScratchRegister]) (by decide) (by decide) firstEffect (by
      apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 70) (imm := 137) (dst := r 5) (unsigned := false) (width := 8) rfl (source31 (linearWrite_value _ _ _ _ _ (by decide)))
      change ReadGrant allow mapping (staged base t2 70) ((conn + 2047) + 137) 8
      rw [BitVec.add_assoc]
      exact (readFirst _ firstStage))
  let t3 := linearWrite base t2 70 .x5 first
  have strideEffect : (executeSite (instructionAt 74)).run (staged base t3 74) =
      .ok (.Retire_Success ()) (put (staged base t3 74) .x15 352) := rfl
  obtain ⟨strideRan, strideFrame, stridePC⟩ := prefixLinear platform firstFrame (off := 74)
    (by decide) firstPC .x15 352 (by simp [ScratchRegister]) (by decide) (by decide) strideEffect
  refine ⟨_, ((((tableRan.append baseRan).append offsetRan).append firstRan).append strideRan),
    strideFrame, stridePC, rfl, ?_, ?_, linearWrite_value _ _ _ _ _ (by decide), ?_⟩
  · exact (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (linearWrite_value _ _ _ _ _ (by decide))))
  · exact (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  · intro reg hp hn h5 h10 h15 h31
    exact (linearWrite_reg _ _ _ _ _ _ hp hn h15).trans
      ((linearWrite_reg _ _ _ _ _ _ hp hn h5).trans
        ((linearWrite_reg _ _ _ _ _ _ hp hn h31).trans
          ((linearWrite_reg _ _ _ _ _ _ hp hn h10).trans (linearWrite_reg _ _ _ _ _ _ hp hn h5))))

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem multiplyLowEffect {s after : RAMMachine} (lhs rhs dst : regidx) (index step : Address)
    (cursor : (rX_bits lhs).run s = .ok index s)
    (stride : (rX_bits rhs).run s = .ok step s)
    (written : (wX_bits dst (index * step)).run s = .ok () after) :
    (execute_MUL rhs lhs dst { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, cursor, stride, run_pure]
  erw [lowMul, written]
  rfl

/-- Registers that carry the loop's permanent parameters. -/
def ScanRegs (s t : RAMMachine) : Prop :=
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 →
    reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x31 → t.regs.get? reg = s.regs.get? reg

theorem ScanRegs.trans {s t u : RAMMachine} (first : ScanRegs s t) (last : ScanRegs t u) :
    ScanRegs s u :=
  fun reg hp hn h5 h6 h7 h16 h17 h31 =>
    (last reg hp hn h5 h6 h7 h16 h17 h31).trans (first reg hp hn h5 h6 h7 h16 h17 h31)

theorem ScanRegs.refl (s : RAMMachine) : ScanRegs s s := fun _ _ _ _ _ _ _ _ _ => rfl

theorem scanRegs_route (base : Address) (s : RAMMachine) (off target : Nat) (take : Bool) :
    ScanRegs s (routed base s off target take) :=
  fun reg hp hn _ _ _ _ _ _ => routed_reg _ _ _ _ _ reg hp hn

theorem scanRegs_write (base : Address) (s : RAMMachine) (off : Nat) (dst : Register)
    (v : RegisterType dst) (changed : dst = .x5 ∨ dst = .x6 ∨ dst = .x7 ∨ dst = .x16 ∨ dst = .x17 ∨ dst = .x31) :
    ScanRegs s (linearWrite base s off dst v) := by
  intro reg hp hn h5 h6 h7 h16 h17 h31
  apply linearWrite_reg _ _ _ _ _ _ hp hn
  rcases changed with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem scan_end {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 78))
    (endIndex : s.regs.get? .x5 = some (-1)) (sentinel : s.regs.get? .x14 = some (-1)) :
    ∃ t, ExactSteps allow base 1 s t ∧ BodyFrame footprint entry t ∧ t.regs.get? .PC = some (address base 262) ∧
      t.mem = s.mem ∧ ScanRegs s t := by
  obtain ⟨ran, kept, result⟩ :=
    prefixBranch platform frame (off := 78) (target := 262) (by decide) (by decide) pc
      184 (r 5) (r 14) (-1) (-1) .BEQ true rfl (Or.inr (Or.inr (Or.inl rfl)))
      (by decide) (stage_read5 endIndex) (stage_read14 sentinel) rfl
  exact ⟨_, ran, kept, result, routed_mem _ _ _ _ _, scanRegs_route _ _ _ _ _⟩

/-- A nonterminal index is multiplied by the slot stride. The helper reads the
list link before testing the stream ID, so an unused slot still advances. -/
theorem scan_head {mapping : LinuxMapping} {footprint : Nat → Prop} {base table index : Address}
    {entry s : RAMMachine} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 78))
    (atIndex : s.regs.get? .x5 = some index) (liveIndex : index ≠ -1)
    (atTable : s.regs.get? .x10 = some table) (sentinel : s.regs.get? .x14 = some (-1))
    (atStride : s.regs.get? .x15 = some 352)
    (readNext : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (table + index * 352 + 24) 8)
    (readID : ∀ m, BodyFrame footprint entry m → ReadGrant allow mapping m (table + index * 352 + 32) 8) :
    let slot := table + index * 352
    let id := mappedBytes mapping (slot + 32) 8
    ∃ t, ExactSteps allow base 6 s t ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (if id = -1 then 78 else 100)) ∧
      t.regs.get? .x5 = some (mappedBytes mapping (slot + 24) 8) ∧
      t.regs.get? .x6 = some slot ∧ t.mem = s.mem ∧ ScanRegs s t := by
  intro slot id
  let delta := index * 352
  let q := routed base s 78 262 false
  have unequal : branchCond index (-1) .BEQ = false := beq_eq_false_iff_ne.mpr liveIndex
  obtain ⟨guardRan, guardFrame, guardPC⟩ :=
    prefixBranch platform frame (off := 78) (target := 262) (by decide) (by decide) pc
      184 (r 5) (r 14) index (-1) .BEQ false rfl (Or.inr (Or.inr (Or.inl rfl)))
      (by decide) (stage_read5 atIndex) (stage_read14 sentinel) unequal
  have qIndex : q.regs.get? .x5 = some index :=
    (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atIndex
  have qStride : q.regs.get? .x15 = some 352 :=
    (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atStride
  have qTable : q.regs.get? .x10 = some table :=
    (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atTable
  have mulEffect : (executeSite (instructionAt 82)).run (staged base q 82) =
      .ok (.Retire_Success ()) (put (staged base q 82) .x6 delta) := by
    change (execute_MUL (r 15) (r 5) (r 6)
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run (staged base q 82) = _
    exact multiplyLowEffect _ _ _ index 352 (stage_read5 qIndex) (stage_read15 qStride) rfl
  obtain ⟨mulRan, mulFrame, mulPC⟩ := prefixLinear platform guardFrame (off := 82)
    (by decide) guardPC .x6 delta (by simp [ScratchRegister]) (by decide) (by decide) mulEffect
  let u := linearWrite base q 82 .x6 delta
  have addEffect : (executeSite (instructionAt 86)).run (staged base u 86) =
      .ok (.Retire_Success ()) (put (staged base u 86) .x6 slot) := by
    change (execute_RTYPE (r 10) (r 6) (r 6) .ADD).run (staged base u 86) = _
    have ptr : u.regs.get? .x10 = some table :=
      (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans qTable
    have slotAddr : delta + table = slot := BitVec.add_comm _ _
    refine add_effect _ _ _ delta table
      (stage_read6 (linearWrite_value _ _ _ _ _ (by decide))) (stage_read10 ptr) ?_
    rw [slotAddr]
    rfl
  obtain ⟨addRan, addFrame, addPC⟩ := prefixLinear platform mulFrame (off := 86)
    (by decide) mulPC .x6 slot (by simp [ScratchRegister]) (by decide) (by decide) addEffect
  let v := linearWrite base u 86 .x6 slot
  let next := mappedBytes mapping (slot + 24) 8
  have vSlot : v.regs.get? .x6 = some slot := linearWrite_value _ _ _ _ _ (by decide)
  have nextEffect : (executeSite (instructionAt 88)).run (staged base v 88) =
      .ok (.Retire_Success ()) (put (staged base v 88) .x5 next) := by
    change (execute_LOAD 24 (r 6) (r 5) false 8).run (staged base v 88) = _
    have frameAt : BodyFrame footprint entry (staged base v 88) :=
      bodyFrame_trans addFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
    have grant : ReadGrant allow mapping (staged base v 88) (slot + sign_extend (m := 64) (24#12)) 8 :=
      readNext _ frameAt
    exact load_word_effect (imm := 24#12) (stage_read6 vSlot) grant rfl
  obtain ⟨nextRan, nextFrame, nextPC⟩ := prefixLinear platform addFrame (off := 88)
    (by decide) addPC .x5 next (by simp [ScratchRegister]) (by decide) (by decide) nextEffect (by
      apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 88) (imm := 24) (dst := r 5) (unsigned := false) (width := 8) rfl (source6 vSlot)
      exact (readNext (staged base v 88) (stageBodyFrame addFrame)))
  let w := linearWrite base v 88 .x5 next
  have wSlot : w.regs.get? .x6 = some slot :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans vSlot
  have idEffect : (executeSite (instructionAt 92)).run (staged base w 92) =
      .ok (.Retire_Success ()) (put (staged base w 92) .x7 id) := by
    change (execute_LOAD 32 (r 6) (r 7) false 8).run (staged base w 92) = _
    have frameAt : BodyFrame footprint entry (staged base w 92) :=
      bodyFrame_trans nextFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
    have grant : ReadGrant allow mapping (staged base w 92) (slot + sign_extend (m := 64) (32#12)) 8 :=
      readID _ frameAt
    exact load_word_effect (imm := 32#12) (stage_read6 wSlot) grant rfl
  obtain ⟨idRan, idFrame, idPC⟩ := prefixLinear platform nextFrame (off := 92)
    (by decide) nextPC .x7 id (by simp [ScratchRegister]) (by decide) (by decide) idEffect (by
      apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 92) (imm := 32) (dst := r 7) (unsigned := false) (width := 8) rfl (source6 wSlot)
      exact (readID (staged base w 92) (stageBodyFrame nextFrame)))
  let x := linearWrite base w 92 .x7 id
  have toIDRegs : ScanRegs s x :=
    ((((scanRegs_route _ _ _ _ _).trans (scanRegs_write _ _ _ _ _ (Or.inr (Or.inl rfl)))).trans
      (scanRegs_write _ _ _ _ _ (Or.inr (Or.inl rfl)))).trans
        (scanRegs_write _ _ _ _ _ (Or.inl rfl))).trans
          (scanRegs_write _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  have atSentinel : x.regs.get? .x14 = some (-1) :=
    (toIDRegs _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans sentinel
  let skip := id == -1
  obtain ⟨idBranch, finalFrame, finalPC⟩ :=
    prefixBranch platform idFrame (off := 96) (target := 78) (by decide) (by decide) idPC
      (-18) (r 7) (r 14) id (-1) .BEQ skip rfl (Or.inr (Or.inr (Or.inl rfl)))
      (by decide) (stage_read7 (linearWrite_value _ _ _ _ _ (by decide))) (stage_read14 atSentinel) rfl
  refine ⟨_, (((((guardRan.append mulRan).append addRan).append nextRan).append idRan).append idBranch),
    finalFrame, ?_, ?_, ?_, routed_mem _ _ _ _ _, toIDRegs.trans (scanRegs_route _ _ _ _ _)⟩
  · by_cases sentinelID : id = -1
    · have skipYes : skip = true := beq_iff_eq.mpr sentinelID
      simpa only [skipYes, if_pos sentinelID, if_true] using finalPC
    · have skipNo : skip = false := beq_eq_false_iff_ne.mpr sentinelID
      simpa only [skipNo, if_neg sentinelID, Bool.false_eq_true, if_false] using finalPC
  · exact (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (linearWrite_value _ _ _ _ _ (by decide)))
  · exact (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans wSlot)

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.enter_arguments
#print axioms Quic.AppPending.RISCV64.select_mode
#print axioms Quic.AppPending.RISCV64.strict_gate
#print axioms Quic.AppPending.RISCV64.control_gate
#print axioms Quic.AppPending.RISCV64.setup_scan
#print axioms Quic.AppPending.RISCV64.scan_head
