import Proofs.QuicDetectLossRISCV64Deadline

noncomputable section

namespace Quic.DetectLoss.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (decodeRegister executeBranch branchCond pauseEnabled add_immediate)
open Expected (MachineEvent Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def reg (n : BitVec 5) : regidx := .Regidx n

private def stage (s : RAMMachine) (pc : Word) (width : Word) :=
  put s .nextPC (pc + width)

private def nextBranch (s : RAMMachine) (pc : Word) (imm : BitVec 13) (take : Bool) :=
  if take then
    let dest := pc + sign_extend (m := 64) imm
    put (put (stage s pc 4) .nextPC dest) .PC dest
  else put (stage s pc 4) .PC (pc + 4)

private theorem retireBranch (s : RAMMachine) (pc : Word)
    (word : BitVec 32) (imm : BitVec 13) (lhsReg rhsReg : regidx) (op : bop)
    (lhs rhs : Word)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base word) s)
    (decoded : (encdec_backwards word).run s = .ok (.BTYPE (imm, rhsReg, lhsReg, op)) s)
    (left : (rX_bits lhsReg).run (stage s pc 4) = .ok lhs (stage s pc 4))
    (right : (rX_bits rhsReg).run (stage s pc 4) = .ok rhs (stage s pc 4))
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (stage s pc 4) = .ok true (stage s pc 4))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (retireFetched execute).run s = .ok true (nextBranch s pc imm (branchCond lhs rhs op)) := by
  let staged := stage s pc 4
  have stagePC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  let target := pc + sign_extend (m := 64) imm
  have effect := executeBranch staged pc imm lhsReg rhsReg lhs rhs stagePC left right
    aligned compressed op supported
  unfold nextBranch
  cases choose : branchCond lhs rhs op with
  | false =>
      rw [choose, if_neg (by decide : false ≠ true)] at effect
      simp only [Bool.false_eq_true, if_false]
      exact retire_base execute word (.BTYPE (imm, rhsReg, lhsReg, op)) pc (pc + 4)
        atPC fetched decoded effect (read_put _ _ _)
  | true =>
      rw [choose, if_pos rfl] at effect
      simp only [if_true]
      exact retire_base execute word (.BTYPE (imm, rhsReg, lhsReg, op)) pc target
        atPC fetched decoded effect (read_put _ _ _)

private def loadImmediate (s : RAMMachine) (pc : Word) (value : Word) :=
  put (put (stage s pc 2) .x29 value) .PC (pc + 2)

private theorem retireMinusOne (s : RAMMachine) (pc : Word)
    (half : BitVec 16)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC half) s)
    (decoded : (encdec_compressed_backwards half).run s = .ok (.C_LI (-1, reg 29)) s) :
    (retireFetched execute).run s = .ok true (loadImmediate s pc (-1)) := by
  let post := put (stage s pc 2) .x29 (-1)
  have exec : (execute (.C_LI (-1, reg 29))).run (stage s pc 2) = .ok (.Retire_Success ()) post :=
    add_immediate (-1) (reg 0) (reg 29) 0 rfl rfl
  have next : post.regs.get? .nextPC = some (pc + 2) :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x29)).trans (read_put _ _ _)
  exact retire_compressed execute half (.C_LI (-1, reg 29)) pc (pc + 2)
    atPC fetched decoded exec next

private theorem read7 (s : RAMMachine) (value : Word) (h : s.regs.get? .x7 = some value) :
    (rX_bits (reg 7)).run s = .ok value s := by
  simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x7 _ h

private theorem read21 (s : RAMMachine) (value : Word) (h : s.regs.get? .x21 = some value) :
    (rX_bits (reg 21)).run s = .ok value s := by
  simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x21 _ h

private theorem read29 (s : RAMMachine) (value : Word) (h : s.regs.get? .x29 = some value) :
    (rX_bits (reg 29)).run s = .ok value s := by
  simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x29 _ h

def wordAt (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

private theorem linkedWords :
    halfword 278 = 0x5efd#16 ∧ wordAt 280 = 0x01da8463#32 ∧ wordAt 284 = 0x007afd63#32 := by
  decide +kernel

private theorem observePlain (base : Word) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 off))
    (fits : off < 2^64) (site : off ∈ offsets) (scalar : off = 268 ∨ off = 272 ∨ off = 274 ∨ off = 278 ∨ off = 280 ∨ off = 284) :
    observe base s = some
      (if (base + BitVec.ofNat 64 off).toNat % 4 = 0
        then [MachineEvent.fetch (base + BitVec.ofNat 64 off) 4]
        else MachineEvent.fetch (base + BitVec.ofNat 64 off) 2 ::
          if width off = 4 then [MachineEvent.fetch (base + BitVec.ofNat 64 off + 2) 2] else []) := by
  unfold observe
  rw [pc]
  have diff : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [show base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  simp only [bind, Option.bind, diff, site, not_true_eq_false, if_false]
  rcases scalar with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def sentinelState (base : Word) (s : RAMMachine) :=
  loadImmediate s (base + 278) (-1)

def ageState (base : Word) (s : RAMMachine) (cutoff : Word) :=
  nextBranch (sentinelState base s) (base + 280) 8 (branchCond cutoff (-1) .BEQ)

/-- The Linux RV64GC executes the compressed sentinel load and the linked
conditional branches. The grants expose only Sail instruction fetch and
feature state at the concrete visited sites. -/
theorem cutoff_gate (base : Word) (s : RAMMachine) (sent cutoff : Word)
    (pc : s.regs.get? .PC = some (base + 278))
    (sentReg : s.regs.get? .x7 = some sent)
    (cutoffReg : s.regs.get? .x21 = some cutoff)
    (unaligned278 : (base + 278).toNat % 4 ≠ 0)
    (aligned280 : (base + 280).toNat % 4 = 0)
    (aligned284 : (base + 284).toNat % 4 = 0)
    (target288 : Sail.BitVec.access (base + 288) 0 = 0#1)
    (target310 : Sail.BitVec.access (base + 310) 0 = 0#1)
    (fetch278 : (fetch ()).run s = .ok (.F_RVC (halfword 278)) s)
    (feature278 : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (fetch280 : let u := sentinelState base s
      (fetch ()).run u = .ok (.F_Base (wordAt 280)) u)
    (landing280 : let u := sentinelState base s
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature280 : let u := stage (sentinelState base s) (base + 280) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (fetch284 : cutoff ≠ -1 → let u := ageState base s cutoff
      (fetch ()).run u = .ok (.F_Base (wordAt 284)) u)
    (landing284 : cutoff ≠ -1 → let u := ageState base s cutoff
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature284 : cutoff ≠ -1 → let u := stage (ageState base s cutoff) (base + 284) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    ∃ t, Fetched base s
      ([.fetch (base + 278) 2, .fetch (base + 280) 4] ++
        if cutoff = -1 then [] else [.fetch (base + 284) 4]) t ∧
      t.regs.get? .PC = some
        (if cutoff ≠ -1 ∧ sent.toNat ≤ cutoff.toNat then base + 310 else base + 288) ∧
      t.mem = s.mem := by
  let u := sentinelState base s
  have pc280 : u.regs.get? .PC = some (base + 280) := by
    have pcPlus : base + 278 + 2 = base + 280 := by bv_omega
    unfold u sentinelState loadImmediate
    rw [pcPlus]
    exact read_put _ _ _
  have d278 : (encdec_compressed_backwards (halfword 278)).run s = .ok (.C_LI (-1, reg 29)) s := by
    rw [linkedWords.1]
    unfold encdec_compressed_backwards reg
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      feature278, ↓reduceIte]
    rfl
  have d280 : (encdec_backwards (wordAt 280)).run u =
      .ok (.BTYPE (8, reg 29, reg 21, .BEQ)) u := by
    have feature : (currentlyEnabled .Ext_Zicfilp).run u = .ok false u := landing280
    rw [linkedWords.2.1]
    unfold encdec_backwards reg
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, feature, ↓reduceIte]
    rfl
  have step278 : (retireFetched execute).run s = .ok true u :=
    retireMinusOne s (base + 278) _ pc fetch278 d278
  have event278 : observe base s = some [.fetch (base + 278) 2] := by
    have e := observePlain base s 278 pc (by decide) (by decide) (by decide)
    have h : (base + 278#64).toNat % 4 ≠ 0 := unaligned278
    simpa only [if_neg h, show width 278 ≠ 4 by decide, if_false] using e
  have event280 : observe base u = some [.fetch (base + 280) 4] := by
    have e := observePlain base u 280 pc280 (by decide) (by decide) (by decide)
    have h : (base + 280#64).toNat % 4 = 0 := aligned280
    simpa only [if_pos h] using e
  have loadedCutoff : (stage u (base + 280) 4).regs.get? .x21 = some cutoff := by
    simpa (disch := decide) only [stage, u, sentinelState, loadImmediate, read_put_other] using cutoffReg
  have loadedSentinel : (stage u (base + 280) 4).regs.get? .x29 = some (-1) := by
    simp (disch := decide) only [stage, u, sentinelState, loadImmediate, read_put_other, read_put]
  have eqTarget : base + 280 + sign_extend (m := 64) (8 : BitVec 13) = base + 288 := by
    change base + 280 + 8#64 = _
    bv_omega
  let v := ageState base s cutoff
  have step280 : (retireFetched execute).run u = .ok true v :=
    retireBranch u (base + 280) _ 8 (reg 21) (reg 29) .BEQ cutoff (-1) pc280 fetch280 d280
      (read21 _ _ loadedCutoff) (read29 _ _ loadedSentinel) (eqTarget.symm ▸ target288)
      feature280 (Or.inr (Or.inr (Or.inl rfl)))
  by_cases unset : cutoff = -1
  · refine ⟨v, ?_, ?_, ?_⟩
    · rw [if_pos unset]
      exact .next (head := [.fetch (base + 278) 2]) (tail := [.fetch (base + 280) 4])
        event278 step278 (.next event280 step280 (.done v))
    · rw [if_neg (fun h => h.1 unset)]
      unfold v ageState nextBranch
      rw [show branchCond cutoff (-1) .BEQ = true by simp [branchCond, unset], if_pos rfl]
      rw [← eqTarget]
      exact read_put _ _ _
    · unfold v ageState nextBranch
      split <;> rfl
  · have skip : branchCond cutoff (-1) .BEQ = false :=
      beq_eq_false_iff_ne.mpr unset
    have advance : base + 280 + 4 = base + 284 := by bv_omega
    have pc284 : v.regs.get? .PC = some (base + 284) := by
      unfold v ageState nextBranch
      rw [skip, if_neg (by decide : false ≠ true), advance]
      exact read_put _ _ _
    have event284 : observe base v = some [.fetch (base + 284) 4] := by
      have e := observePlain base v 284 pc284 (by decide) (by decide) (by decide)
      have h : (base + 284#64).toNat % 4 = 0 := aligned284
      simpa only [if_pos h] using e
    have d284 : (encdec_backwards (wordAt 284)).run v =
        .ok (.BTYPE (26, reg 7, reg 21, .BGEU)) v := by
      have feature : (currentlyEnabled .Ext_Zicfilp).run v = .ok false v := landing284 unset
      rw [linkedWords.2.2]
      unfold encdec_backwards reg
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        pauseEnabled, feature, ↓reduceIte]
      rfl
    let w := stage v (base + 284) 4
    have currentCutoff : w.regs.get? .x21 = some cutoff := by
      simp (disch := decide) only [w, stage, v, ageState, nextBranch, skip, Bool.false_eq_true, if_false,
        read_put_other, sentinelState, loadImmediate, cutoffReg]
    have currentSent : w.regs.get? .x7 = some sent := by
      simp (disch := decide) only [w, stage, v, ageState, nextBranch, skip, Bool.false_eq_true, if_false,
        read_put_other, sentinelState, loadImmediate, sentReg]
    have lossTarget : base + 284 + sign_extend (m := 64) (26 : BitVec 13) = base + 310 := by
      change base + 284 + 26#64 = _
      bv_omega
    let t := nextBranch v (base + 284) 26 (branchCond cutoff sent .BGEU)
    have step284 : (retireFetched execute).run v = .ok true t :=
      retireBranch v (base + 284) _ 26 (reg 21) (reg 7) .BGEU cutoff sent pc284 (fetch284 unset)
        d284 (read21 _ _ currentCutoff) (read7 _ _ currentSent) (lossTarget.symm ▸ target310)
        (feature284 unset) (Or.inl rfl)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [if_neg unset]
      exact .next (head := [.fetch (base + 278) 2])
        (tail := [.fetch (base + 280) 4, .fetch (base + 284) 4]) event278 step278
        (.next (head := [.fetch (base + 280) 4]) (tail := [.fetch (base + 284) 4])
          event280 step280 (.next event284 step284 (.done t)))
    · simp only [unset, ne_eq, not_false_eq_true, true_and]
      unfold t nextBranch
      have compare : branchCond cutoff sent .BGEU = decide (sent.toNat ≤ cutoff.toNat) := rfl
      rw [compare]
      by_cases old : sent.toNat ≤ cutoff.toNat
      · rw [if_pos old, decide_eq_true old, if_pos rfl, lossTarget]
        exact read_put _ _ _
      · rw [if_neg old, decide_eq_false old, if_neg (by decide : false ≠ true)]
        rw [show base + 284 + 4 = base + 288 by bv_omega]
        exact read_put _ _ _
    · unfold t v ageState nextBranch
      rw [skip, if_neg (by decide : false ≠ true)]
      split <;> rfl

def packetDistanceState (base : Word) (s : RAMMachine) (largest number : Word) :=
  put (put (stage s (base + 268) 4) .x28 (largest - number)) .PC (base + 272)

def packetThresholdState (base : Word) (s : RAMMachine) (largest number : Word) :=
  loadImmediate (packetDistanceState base s largest number) (base + 272) 3

private theorem packetWords :
    wordAt 268 = 0x406b8e33#32 ∧ halfword 272 = 0x4e8d#16 ∧ wordAt 274 = 0x03de7263#32 := by
  decide +kernel

/-- The linked RV64GC SUB, C.LI and BGEU use the inclusive packet distance.
The unaligned 32-bit branch uses two 16-bit fetches. -/
theorem packet_number_gate (base : Word) (s : RAMMachine) (largest number : Word)
    (pc : s.regs.get? .PC = some (base + 268))
    (largestReg : s.regs.get? .x23 = some largest)
    (numberReg : s.regs.get? .x6 = some number)
    (ordered : number.toNat ≤ largest.toNat)
    (aligned268 : (base + 268).toNat % 4 = 0)
    (aligned272 : (base + 272).toNat % 4 = 0)
    (unaligned274 : (base + 274).toNat % 4 ≠ 0)
    (target310 : Sail.BitVec.access (base + 310) 0 = 0#1)
    (fetch268 : (fetch ()).run s = .ok (.F_Base (wordAt 268)) s)
    (landing268 : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (fetch272 : let u := packetDistanceState base s largest number
      (fetch ()).run u = .ok (.F_RVC (halfword 272)) u)
    (feature272 : let u := packetDistanceState base s largest number
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (fetch274 : let u := packetThresholdState base s largest number
      (fetch ()).run u = .ok (.F_Base (wordAt 274)) u)
    (landing274 : let u := packetThresholdState base s largest number
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u)
    (feature274 : let u := stage (packetThresholdState base s largest number) (base + 274) 4
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    ∃ t, Fetched base s
      [.fetch (base + 268) 4, .fetch (base + 272) 4, .fetch (base + 274) 2, .fetch (base + 276) 2] t ∧
      t.regs.get? .PC = some (if number.toNat + 3 ≤ largest.toNat then base + 310 else base + 278) ∧
      t.mem = s.mem ∧ (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x28 → r ≠ .x29 →
        t.regs.get? r = s.regs.get? r) := by
  let u := packetDistanceState base s largest number
  let v := packetThresholdState base s largest number
  let distance := largest - number
  have plusSub : base + 268 + 4 = base + 272 := by bv_omega
  have plusImm : base + 272 + 2 = base + 274 := by bv_omega
  have plusBranch : base + 274 + 4 = base + 278 := by bv_omega
  let subInstr : instruction := .RTYPE (reg 6, reg 23, reg 28, .SUB)
  have d268 : (encdec_backwards (wordAt 268)).run s = .ok subInstr s := by
    rw [packetWords.1]
    unfold encdec_backwards subInstr reg
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, landing268, ↓reduceIte]
    rfl
  have step268 : (retireFetched execute).run s = .ok true u := by
    let staged := stage s (base + 268) 4
    let post := put staged .x28 distance
    have l : staged.regs.get? .x23 = some largest :=
      (read_put_other _ _ _ _ (by decide : Register.x23 ≠ .nextPC)).trans largestReg
    have r : staged.regs.get? .x6 = some number :=
      (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans numberReg
    have left : (rX_bits (reg 23)).run staged = .ok largest staged := by
      simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x23 _ l
    have right : (rX_bits (reg 6)).run staged = .ok number staged := by
      simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ r
    have exec : (execute subInstr).run staged = .ok (.Retire_Success ()) post := by
      change (execute_RTYPE (reg 6) (reg 23) (reg 28) .SUB).run _ = _
      simp only [execute_RTYPE, run_bind, left, right]
      rfl
    have next : post.regs.get? .nextPC = some (base + 272) := by
      rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x28)]
      unfold staged stage
      rw [plusSub]
      exact read_put _ _ _
    exact retire_base execute _ subInstr (base + 268) (base + 272) pc fetch268 d268 exec next
  have pc272 : u.regs.get? .PC = some (base + 272) := read_put _ _ _
  have d272 : (encdec_compressed_backwards (halfword 272)).run u = .ok (.C_LI (3, reg 29)) u := by
    have feature : (currentlyEnabled .Ext_Zca).run u = .ok true u := feature272
    rw [packetWords.2.1]
    unfold encdec_compressed_backwards reg
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, feature, ↓reduceIte]
    rfl
  have step272 : (retireFetched execute).run u = .ok true v := by
    let staged := stage u (base + 272) 2
    let post := put staged .x29 3
    have exec : (execute (.C_LI (3, reg 29))).run staged = .ok (.Retire_Success ()) post :=
      add_immediate 3 (reg 0) (reg 29) 0 rfl rfl
    have next : post.regs.get? .nextPC = some (base + 274) := by
      rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x29)]
      unfold staged stage
      rw [plusImm]
      exact read_put _ _ _
    unfold v packetThresholdState loadImmediate
    rw [plusImm]
    exact retire_compressed execute _ (.C_LI (3, reg 29)) (base + 272) (base + 274)
      pc272 fetch272 d272 exec next
  have pc274 : v.regs.get? .PC = some (base + 274) := by
    unfold v packetThresholdState loadImmediate
    rw [plusImm]
    exact read_put _ _ _
  have d274 : (encdec_backwards (wordAt 274)).run v = .ok (.BTYPE (36, reg 29, reg 28, .BGEU)) v := by
    have feature : (currentlyEnabled .Ext_Zicfilp).run v = .ok false v := landing274
    rw [packetWords.2.2]
    unfold encdec_backwards reg
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled,
      feature, ↓reduceIte]
    rfl
  let w := stage v (base + 274) 4
  have left : (rX_bits (reg 28)).run w = .ok distance w := by
    have h : w.regs.get? .x28 = some distance := by
      simp (disch := decide) only [w, v, stage, packetThresholdState, loadImmediate, packetDistanceState,
        read_put_other, read_put, distance]
    simpa [reg, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x28 _ h
  have right : (rX_bits (reg 29)).run w = .ok 3 w := by
    apply read29
    simp (disch := decide) only [w, v, stage, packetThresholdState, loadImmediate, read_put_other, read_put]
  have lossTarget : base + 274 + sign_extend (m := 64) (36 : BitVec 13) = base + 310 := by
    change base + 274 + 36#64 = _
    bv_omega
  let t := nextBranch v (base + 274) 36 (branchCond distance 3 .BGEU)
  have step274 : (retireFetched execute).run v = .ok true t :=
    retireBranch v (base + 274) _ 36 (reg 28) (reg 29) .BGEU distance 3 pc274 fetch274 d274
      left right (lossTarget.symm ▸ target310) feature274 (Or.inl rfl)
  have event268 : observe base s = some [.fetch (base + 268) 4] := by
    have e := observePlain base s 268 pc (by decide) (by decide) (by decide)
    have h : (base + 268#64).toNat % 4 = 0 := aligned268
    simpa only [if_pos h] using e
  have event272 : observe base u = some [.fetch (base + 272) 4] := by
    have e := observePlain base u 272 pc272 (by decide) (by decide) (by decide)
    have h : (base + 272#64).toNat % 4 = 0 := aligned272
    simpa only [if_pos h] using e
  have event274 : observe base v = some [.fetch (base + 274) 2, .fetch (base + 276) 2] := by
    have e := observePlain base v 274 pc274 (by decide) (by decide) (by decide)
    have h : (base + 274#64).toNat % 4 ≠ 0 := unaligned274
    have following : base + 274#64 + 2 = base + 276 := by bv_omega
    simpa only [if_neg h, show width 274 = 4 by decide, if_true, following] using e
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · exact .next (head := [.fetch (base + 268) 4])
      (tail := [.fetch (base + 272) 4, .fetch (base + 274) 2, .fetch (base + 276) 2]) event268 step268
      (.next (head := [.fetch (base + 272) 4]) (tail := [.fetch (base + 274) 2, .fetch (base + 276) 2])
        event272 step272 (.next event274 step274 (.done t)))
  · have dist : distance.toNat = largest.toNat - number.toNat := BitVec.toNat_sub_of_le ordered
    have cond : branchCond distance 3 .BGEU = decide (number.toNat + 3 ≤ largest.toNat) := by
      change decide (3 ≤ distance.toNat) = _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, dist]
      omega
    unfold t nextBranch
    rw [cond]
    by_cases h : number.toNat + 3 ≤ largest.toNat
    · rw [if_pos h, decide_eq_true h, if_pos rfl, lossTarget]
      exact read_put _ _ _
    · rw [if_neg h, decide_eq_false h, if_neg (by decide : false ≠ true),
        plusBranch]
      exact read_put _ _ _
  · unfold t nextBranch
    split <;> rfl
  · intro r npc nnext n28 n29
    unfold t nextBranch
    split <;> simp only [stage, v, packetThresholdState, loadImmediate, packetDistanceState,
      read_put_other _ _ _ _ npc, read_put_other _ _ _ _ nnext, read_put_other _ _ _ _ n28,
      read_put_other _ _ _ _ n29]

end Quic.DetectLoss.RISCV64
