import Proofs.QuicStreamFindRISCV64RAM
import Proofs.QuicStreamFindBounds

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem Environment.misaOf {e : Environment} {s : RAMMachine}
    (frame : Frame e.footprint e.entry s) : s.regs.get? .misa = some 0x800000000014112d#64 :=
  (frame.1 .misa (by simp [Scratch])).symm.trans e.misa

private theorem Environment.landing {e : Environment} {s : RAMMachine}
    (frame : Frame e.footprint e.entry s) : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_pads_disabled s ((frame.1 .cur_privilege (by simp [Scratch])).symm.trans e.user)
    (user_landing_disabled s (e.misaOf frame)
      ((frame.1 .senvcfg (by simp [Scratch])).symm.trans e.senvcfg)
      ((frame.1 .menvcfg (by simp [Scratch])).symm.trans e.menvcfg))

private theorem Environment.pc_aligned (e : Environment) (offset : Nat) (even : offset % 2 = 0) :
    Sail.BitVec.access (e.pc offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [Environment.pc, BitVec.toNat_add, BitVec.toNat_ofNat]
  have divides : 2 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ divides, Nat.add_mod, Nat.mod_mod_of_dvd _ divides, e.aligned, even]

private theorem Environment.retire (e : Environment) (row : Nat × Encoding × instruction)
    (member : row ∈ instructions) (even : row.1 % 2 = 0) {s after : RAMMachine}
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc row.1))
    (effect : (executeSite row.2.2).run (put s .nextPC (e.pc row.1 + BitVec.ofNat 64 row.2.1.width)) =
      .ok (.Retire_Success ()) after)
    {next : Address} (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put after .PC next) := by
  obtain ⟨wordScope, lowScope, upperScope⟩ := e.codeScope row member
  have fetched := fetch_under_frame e.platform frame (e.pc row.1) (siteHalf row.1) (siteHalf (row.1 + 2))
    wordScope lowScope upperScope (e.code row member) e.misa atPC (e.pc_aligned row.1 even)
  rw [site_fetch_result row member] at fetched
  exact retire_linked row member _ _ atPC fetched (zca_enabled s (e.misaOf frame))
    (e.landing frame) (e.misaOf frame) effect atNext

private theorem WordGrant.read {e : Environment} {pointer offset data : Address}
    (grant : WordGrant e (pointer + offset) data) {s : RAMMachine}
    (frame : Frame e.footprint e.entry s) (reg : regidx)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg offset 8 (.Load .Data) false false false).run s = .ok (.Ok data) s :=
  read_under_frame e.platform frame reg pointer offset data e.status e.mode source grant.allowed
    grant.initial grant.unmasked e.mstatus e.mprv e.user e.modeSet grant.aligned grant.contents

theorem Retired.append {base : Address} {s t u : RAMMachine} {xs ys : List Event}
    (prefixRun : Retired base s xs t) (suffixRun : Retired base t ys u) :
    Retired base s (xs ++ ys) u := by
  induction prefixRun with
  | nil => exact suffixRun
  | cons pc step _ ih => exact .cons pc step (ih suffixRun)

theorem Complete.deterministic {base resume : Address} {s x y : RAMMachine} {xs ys : List Event}
    (left : Complete base resume s xs x) (right : Complete base resume s ys y) :
    xs = ys ∧ x = y := by
  obtain ⟨leftRun, leftPC, leftOpen⟩ := left
  induction leftRun generalizing ys y with
  | nil initial =>
    obtain ⟨rightRun, _, rightOpen⟩ := right
    cases rightRun with
    | nil => exact ⟨rfl, rfl⟩
    | @cons _ _ _ offset tail pc _ _ =>
      exact ((rightOpen (observe initial offset) List.mem_cons_self).2 (Option.some.inj (pc.symm.trans leftPC))).elim
  | @cons initial middle final offset tail pc step remaining ih =>
    obtain ⟨rightRun, rightPC, rightOpen⟩ := right
    cases rightRun with
    | nil => exact ((leftOpen (observe initial offset) List.mem_cons_self).2 (Option.some.inj (pc.symm.trans rightPC))).elim
    | @cons _ other _ offset' tail' pc' step' remaining' =>
      have stateEq := (EStateM.Result.ok.inj (step.symm.trans step')).2
      subst other
      obtain ⟨traceEq, finalEq⟩ := ih ⟨remaining', rightPC, fun i hi => rightOpen i (List.mem_cons_of_mem _ hi)⟩
        leftPC (fun i hi => leftOpen i (List.mem_cons_of_mem _ hi))
      have owners := Option.some.inj (pc.symm.trans pc')
      have modulo : offset % 2 ^ 64 = offset' % 2 ^ 64 := by
        have normalized : BitVec.ofNat 64 offset = BitVec.ofNat 64 offset' := by bv_omega
        simpa using congrArg BitVec.toNat normalized
      have bound : offset < 2 ^ 64 := Nat.lt_trans (leftOpen (observe initial offset) List.mem_cons_self).1 (by decide)
      have bound' : offset' < 2 ^ 64 := Nat.lt_trans (rightOpen (observe initial offset') List.mem_cons_self).1 (by decide)
      rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt bound'] at modulo
      exact ⟨by rw [modulo, traceEq], finalEq⟩

private def staged (e : Environment) (s : RAMMachine) (offset width : Nat) : RAMMachine :=
  put s .nextPC (e.pc offset + BitVec.ofNat 64 width)

private def advance (e : Environment) (s : RAMMachine) (offset width : Nat)
    (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (staged e s offset width) reg value) .PC (e.pc (offset + width))

private theorem stage_frame (e : Environment) {s : RAMMachine} (offset width : Nat)
    (frame : Frame e.footprint e.entry s) : Frame e.footprint e.entry (staged e s offset width) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [Scratch]))

private theorem advance_frame (e : Environment) {s : RAMMachine} (offset width : Nat)
    (frame : Frame e.footprint e.entry s) (reg : Register) (value : RegisterType reg) (scratch : Scratch reg) :
    Frame e.footprint e.entry (advance e s offset width reg value) :=
  frame_trans (frame_trans (stage_frame e offset width frame) (frame_put _ _ _ _ scratch))
    (frame_put _ _ _ _ (by simp [Scratch]))

private theorem pc_add (e : Environment) (offset width : Nat) :
    e.pc offset + BitVec.ofNat 64 width = e.pc (offset + width) := by
  simp only [Environment.pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem advance_retire (e : Environment) (row : Nat × Encoding × instruction)
    (member : row ∈ instructions) (even : row.1 % 2 = 0) {s : RAMMachine}
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc row.1))
    (reg : Register) (value : RegisterType reg) (differs : .nextPC ≠ reg)
    (effect : (executeSite row.2.2).run (staged e s row.1 row.2.1.width) =
      .ok (.Retire_Success ()) (put (staged e s row.1 row.2.1.width) reg value)) :
    (retireFetched executeSite).run s = .ok true (advance e s row.1 row.2.1.width reg value) := by
  apply e.retire row member even frame atPC effect
  rw [read_put_other _ _ _ _ differs, staged, read_put, pc_add]

private theorem advance_read_pc (e : Environment) (s : RAMMachine) (offset width : Nat)
    (reg : Register) (value : RegisterType reg) :
    (advance e s offset width reg value).regs.get? .PC = some (e.pc (offset + width)) :=
  read_put _ _ _

private theorem advance_read_dest (e : Environment) (s : RAMMachine) (offset width : Nat)
    (reg : Register) (value : RegisterType reg) (differs : reg ≠ .PC) :
    (advance e s offset width reg value).regs.get? reg = some value := by
  rw [advance, read_put_other _ _ _ _ differs, read_put]

private theorem advance_read_other (e : Environment) (s : RAMMachine) (offset width : Nat)
    (reg : Register) (value : RegisterType reg) (query : Register)
    (diffPC : query ≠ .PC) (diffNext : query ≠ .nextPC) (diffDest : query ≠ reg) :
    (advance e s offset width reg value).regs.get? query = s.regs.get? query := by
  rw [advance, read_put_other _ _ _ _ diffPC, read_put_other _ _ _ _ diffDest,
    staged, read_put_other _ _ _ _ diffNext]

private theorem retire_table (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc 0))
    (pointer data : Address) (atReg : s.regs.get? .x10 = some pointer)
    (grant : WordGrant e (pointer + 928) data) :
    (retireFetched executeSite).run s = .ok true (advance e s 0 4 .x5 data) := by
  let stage := staged e s 0 4
  have sourceReg : stage.regs.get? .x10 = some pointer := by
    rw [show stage = put s .nextPC (e.pc 0 + 4) from rfl,
      read_put_other _ _ _ _ (by decide)]
    exact atReg
  have source : (rX_bits (r 10)).run stage = .ok pointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ sourceReg]
  exact advance_retire e (0, .full 0x3a053283, .LOAD (928, r 10, r 5, false, 8)) (by simp [instructions])
    (by decide) frame atPC .x5 data (by decide)
    (read_table stage data (grant.read (stage_frame e 0 4 frame) (r 10) source))

private theorem retire_head (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc 4))
    (pointer data : Address) (atReg : s.regs.get? .x11 = some pointer)
    (grant : WordGrant e (pointer + 0) data) :
    (retireFetched executeSite).run s = .ok true (advance e s 4 4 .x6 data) := by
  let stage := staged e s 4 4
  have sourceReg : stage.regs.get? .x11 = some pointer := by
    rw [show stage = put s .nextPC (e.pc 4 + 4) from rfl,
      read_put_other _ _ _ _ (by decide)]
    exact atReg
  have source : (rX_bits (r 11)).run stage = .ok pointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x11 _ sourceReg]
  exact advance_retire e (4, .full 0x0005b303, .LOAD (0, r 11, r 6, false, 8)) (by simp [instructions])
    (by decide) frame atPC .x6 data (by decide)
    (read_head stage data (grant.read (stage_frame e 4 4 frame) (r 11) source))

private theorem retire_query (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc 8))
    (pointer data : Address) (atReg : s.regs.get? .x12 = some pointer)
    (grant : WordGrant e (pointer + 0) data) :
    (retireFetched executeSite).run s = .ok true (advance e s 8 2 .x12 data) := by
  let stage := staged e s 8 2
  have sourceReg : stage.regs.get? .x12 = some pointer := by
    rw [show stage = put s .nextPC (e.pc 8 + 2) from rfl,
      read_put_other _ _ _ _ (by decide)]
    exact atReg
  have source : (rX_bits (r 12)).run stage = .ok pointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x12 _ sourceReg]
  exact advance_retire e (8, .compressed 0x6210, .C_LD (0, cr 4, cr 4)) (by simp [instructions])
    (by decide) frame atPC .x12 data (by decide)
    (read_query stage data (grant.read (stage_frame e 8 2 frame) (r 12) source))

private theorem retire_id (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc 30))
    (pointer data : Address) (atReg : s.regs.get? .x29 = some pointer)
    (grant : WordGrant e (pointer + 32) data) :
    (retireFetched executeSite).run s = .ok true (advance e s 30 4 .x30 data) := by
  let stage := staged e s 30 4
  have sourceReg : stage.regs.get? .x29 = some pointer := by
    rw [show stage = put s .nextPC (e.pc 30 + 4) from rfl,
      read_put_other _ _ _ _ (by decide)]
    exact atReg
  have source : (rX_bits (r 29)).run stage = .ok pointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x29 _ sourceReg]
  exact advance_retire e (30, .full 0x020ebf03, .LOAD (32, r 29, r 30, false, 8)) (by simp [instructions])
    (by decide) frame atPC .x30 data (by decide)
    (read_id stage data (grant.read (stage_frame e 30 4 frame) (r 29) source))

private theorem retire_next (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (atPC : s.regs.get? .PC = some (e.pc 38))
    (pointer data : Address) (atReg : s.regs.get? .x29 = some pointer)
    (grant : WordGrant e (pointer + 24) data) :
    (retireFetched executeSite).run s = .ok true (advance e s 38 4 .x6 data) := by
  let stage := staged e s 38 4
  have sourceReg : stage.regs.get? .x29 = some pointer := by
    rw [show stage = put s .nextPC (e.pc 38 + 4) from rfl,
      read_put_other _ _ _ _ (by decide)]
    exact atReg
  have source : (rX_bits (r 29)).run stage = .ok pointer stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x29 _ sourceReg]
  exact advance_retire e (38, .full 0x018eb303, .LOAD (24, r 29, r 6, false, 8)) (by simp [instructions])
    (by decide) frame atPC .x6 data (by decide)
    (read_next stage data (grant.read (stage_frame e 38 4 frame) (r 29) source))

private def branchAt (e : Environment) (s : RAMMachine) (offset : Nat) (taken : Bool) : RAMMachine :=
  let target := e.pc (if taken then 44 else offset + 4)
  let stage := staged e s offset 4
  put (if taken then put stage .nextPC target else stage) .PC target

private theorem branch_frame (e : Environment) {s : RAMMachine} (offset : Nat) (taken : Bool)
    (frame : Frame e.footprint e.entry s) : Frame e.footprint e.entry (branchAt e s offset taken) :=
  by
    cases taken
    · exact frame_trans (stage_frame e offset 4 frame) (frame_put _ _ _ _ (by simp [Scratch]))
    · exact frame_trans
        (frame_trans (stage_frame e offset 4 frame) (frame_put _ _ _ _ (by simp [Scratch])))
        (frame_put _ _ _ _ (by simp [Scratch]))

private theorem branch_read (e : Environment) (s : RAMMachine) (offset : Nat) (taken : Bool)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (branchAt e s offset taken).regs.get? reg = s.regs.get? reg := by
  unfold branchAt
  cases taken <;> simp only [Bool.false_eq_true, if_true, if_false, staged,
    read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]

private theorem branch_pc (e : Environment) (s : RAMMachine) (offset : Nat) (taken : Bool) :
    (branchAt e s offset taken).regs.get? .PC = some (e.pc (if taken then 44 else offset + 4)) :=
  read_put _ _ _

private theorem retire_sentinel (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 16))
    (lhs rhs : Address) (atLHS : s.regs.get? .x6 = some lhs) (atRHS : s.regs.get? .x28 = some rhs) :
    (retireFetched executeSite).run s = .ok true (branchAt e s 16 (decide (lhs = rhs))) := by
  let stage := staged e s 16 4
  have stageFrame := stage_frame e 16 4 frame
  have stagePC : stage.regs.get? .PC = some (e.pc 16) :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc
  have stageLHS : stage.regs.get? .x6 = some lhs :=
    (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans atLHS
  have stageRHS : stage.regs.get? .x28 = some rhs :=
    (read_put_other _ _ _ _ (by decide : Register.x28 ≠ .nextPC)).trans atRHS
  have readLHS : (rX_bits (r 6)).run stage = .ok lhs stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ stageLHS]
  have readRHS : (rX_bits (r 28)).run stage = .ok rhs stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x28 _ stageRHS]
  have target : e.pc 16 + sign_extend (m := 64) (28 : BitVec 13) = e.pc 44 := pc_add e 16 28
  have alignment : Sail.BitVec.access (e.pc 16 + sign_extend (m := 64) (28 : BitVec 13)) 0 = 0#1 :=
    target ▸ e.pc_aligned 44 (by decide)
  have exec := branch_equal stage (e.pc 16) 28 6 28 lhs rhs stagePC readLHS readRHS alignment
    (zca_enabled stage (e.misaOf stageFrame))
  rw [target] at exec
  by_cases hit : lhs = rhs
  · simp only [branchAt, hit, decide_true, if_true] at *
    exact e.retire (16, .full 0x01c30e63, .BTYPE (28, r 28, r 6, .BEQ))
      (by simp [instructions]) (by decide) frame pc exec (read_put _ _ _)
  · simp only [branchAt, hit, decide_false, if_false] at *
    have stagedAt : stage.regs.get? .nextPC = some (e.pc (16 + 4)) := by
      exact (read_put s .nextPC _).trans (congrArg some (pc_add e 16 4))
    have step := e.retire (16, .full 0x01c30e63, .BTYPE (28, r 28, r 6, .BEQ))
      (by simp [instructions]) (by decide) frame pc exec stagedAt
    exact step

private theorem retire_match (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 34))
    (lhs rhs : Address) (atLHS : s.regs.get? .x30 = some lhs) (atRHS : s.regs.get? .x12 = some rhs) :
    (retireFetched executeSite).run s = .ok true (branchAt e s 34 (decide (lhs = rhs))) := by
  let stage := staged e s 34 4
  have stageFrame := stage_frame e 34 4 frame
  have stagePC : stage.regs.get? .PC = some (e.pc 34) :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc
  have stageLHS : stage.regs.get? .x30 = some lhs :=
    (read_put_other _ _ _ _ (by decide : Register.x30 ≠ .nextPC)).trans atLHS
  have stageRHS : stage.regs.get? .x12 = some rhs :=
    (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans atRHS
  have readLHS : (rX_bits (r 30)).run stage = .ok lhs stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x30 _ stageLHS]
  have readRHS : (rX_bits (r 12)).run stage = .ok rhs stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x12 _ stageRHS]
  have target : e.pc 34 + sign_extend (m := 64) (10 : BitVec 13) = e.pc 44 := pc_add e 34 10
  have alignment : Sail.BitVec.access (e.pc 34 + sign_extend (m := 64) (10 : BitVec 13)) 0 = 0#1 :=
    target ▸ e.pc_aligned 44 (by decide)
  have exec := branch_equal stage (e.pc 34) 10 30 12 lhs rhs stagePC readLHS readRHS alignment
    (zca_enabled stage (e.misaOf stageFrame))
  rw [target] at exec
  by_cases hit : lhs = rhs
  · simp only [branchAt, hit, decide_true, if_true] at *
    exact e.retire (34, .full 0x00cf0563, .BTYPE (10, r 12, r 30, .BEQ))
      (by simp [instructions]) (by decide) frame pc exec (read_put _ _ _)
  · simp only [branchAt, hit, decide_false, if_false] at *
    have stagedAt : stage.regs.get? .nextPC = some (e.pc (34 + 4)) := by
      exact (read_put s .nextPC _).trans (congrArg some (pc_add e 34 4))
    have step := e.retire (34, .full 0x00cf0563, .BTYPE (10, r 12, r 30, .BEQ))
      (by simp [instructions]) (by decide) frame pc exec stagedAt
    exact step

private theorem retire_stride (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 10)) :
    (retireFetched executeSite).run s = .ok true (advance e s 10 4 .x7 352) := by
  exact advance_retire e (10, .full 0x16000393, .ITYPE (352, r 0, r 7, .ADDI))
    (by simp [instructions]) (by decide) frame pc .x7 352 (by decide)
    (by rfl)

private theorem retire_none (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 14)) :
    (retireFetched executeSite).run s = .ok true (advance e s 14 2 .x28 noneWord) := by
  exact advance_retire e (14, .compressed 0x5e7d, .C_LI (-1, r 28))
    (by simp [instructions]) (by decide) frame pc .x28 noneWord (by decide)
    (by rfl)

private theorem retire_multiply (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 20)) (index : Address)
    (at6 : s.regs.get? .x6 = some index)
    (at7 : s.regs.get? .x7 = some 352) :
    (retireFetched executeSite).run s = .ok true (advance e s 20 4 .x6 (index * 352)) := by
  let stage := staged e s 20 4
  have stage6 : stage.regs.get? .x6 = some index :=
    (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans at6
  have read6 : (rX_bits (r 6)).run stage = .ok index stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ stage6]
  have stage7 : stage.regs.get? .x7 = some 352 :=
    (read_put_other _ _ _ _ (by decide : Register.x7 ≠ .nextPC)).trans at7
  have read7 : (rX_bits (r 7)).run stage = .ok 352 stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x7 _ stage7]
  exact advance_retire e (20, .full 0x02730333, .MUL (r 7, r 6, r 6, mulLow))
    (by simp [instructions]) (by decide) frame pc .x6 (index * 352) (by decide)
    (stride_index stage index read6 read7)

private theorem retire_offset (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 24)) (scaled : Address) (table : Address)
    (at6 : s.regs.get? .x6 = some scaled)
    (at5 : s.regs.get? .x5 = some table) :
    (retireFetched executeSite).run s = .ok true (advance e s 24 2 .x6 (scaled + table)) := by
  let stage := staged e s 24 2
  have stage6 : stage.regs.get? .x6 = some scaled :=
    (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans at6
  have read6 : (rX_bits (r 6)).run stage = .ok scaled stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ stage6]
  have stage5 : stage.regs.get? .x5 = some table :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans at5
  have read5 : (rX_bits (r 5)).run stage = .ok table stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ stage5]
  exact advance_retire e (24, .compressed 0x9316, .C_ADD (r 6, r 5))
    (by simp [instructions]) (by decide) frame pc .x6 (scaled + table) (by decide)
    (slot_offset stage scaled table read6 read5)

private theorem retire_pointer (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 26)) (offset : Address) (base : Address)
    (at6 : s.regs.get? .x6 = some offset)
    (at10 : s.regs.get? .x10 = some base) :
    (retireFetched executeSite).run s = .ok true (advance e s 26 4 .x29 (base + offset)) := by
  let stage := staged e s 26 4
  have stage6 : stage.regs.get? .x6 = some offset :=
    (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans at6
  have read6 : (rX_bits (r 6)).run stage = .ok offset stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ stage6]
  have stage10 : stage.regs.get? .x10 = some base :=
    (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans at10
  have read10 : (rX_bits (r 10)).run stage = .ok base stage := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ stage10]
  exact advance_retire e (26, .full 0x00650eb3, .RTYPE (r 6, r 10, r 29, .ADD))
    (by simp [instructions]) (by decide) frame pc .x29 (base + offset) (by decide)
    (slot_pointer stage offset base read6 read10)

private theorem retire_status (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 48)) :
    (retireFetched executeSite).run s = .ok true (advance e s 48 2 .x10 0) := by
  exact advance_retire e (48, .compressed 0x4501, .C_LI (0, r 10))
    (by simp [instructions]) (by decide) frame pc .x10 0 (by decide)
    (by rfl)

private def jumpBack (e : Environment) (s : RAMMachine) : RAMMachine :=
  put (put (staged e s 42 2) .nextPC (e.pc 16)) .PC (e.pc 16)

private theorem jump_frame (e : Environment) {s : RAMMachine}
    (frame : Frame e.footprint e.entry s) : Frame e.footprint e.entry (jumpBack e s) :=
  frame_trans (frame_trans (stage_frame e 42 2 frame) (frame_put _ _ _ _ (by simp [Scratch])))
    (frame_put _ _ _ _ (by simp [Scratch]))

private theorem jump_read (e : Environment) (s : RAMMachine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (jumpBack e s).regs.get? reg = s.regs.get? reg := by
  rw [jumpBack, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, staged, read_put_other _ _ _ _ next]

private theorem retire_jump (e : Environment) (s : RAMMachine)
    (frame : Frame e.footprint e.entry s) (pc : s.regs.get? .PC = some (e.pc 42)) :
    (retireFetched executeSite).run s = .ok true (jumpBack e s) := by
  let stage := staged e s 42 2
  have stagePC : stage.regs.get? .PC = some (e.pc 42) :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc
  have stageNext : stage.regs.get? .nextPC = some (e.pc 42 + 2) := read_put _ _ _
  have target : e.pc 42 - 26#64 = e.pc 16 := by
    have sum : e.pc 16 + 26#64 = e.pc 42 := pc_add e 16 26
    rw [← sum, BitVec.add_sub_cancel]
  have aligned : Sail.BitVec.access (e.pc 42 - 26#64) 0 = 0#1 :=
    target ▸ e.pc_aligned 16 (by decide)
  have exec := jump_loop stage (e.pc 42) (e.pc 42 + 2) stagePC stageNext aligned
    (zca_enabled stage (e.misaOf (stage_frame e 42 2 frame)))
  rw [target] at exec
  exact e.retire (42, .compressed 0xb7dd, .C_J (-13)) (by simp [instructions]) (by decide)
    frame pc exec (read_put _ _ _)

structure LoopEntry (c : Call) (s : RAMMachine) (cursor : Address) : Prop where
  frame : Frame c.env.footprint c.env.entry s
  pc : s.regs.get? .PC = some (c.env.pc 16)
  tableReg : s.regs.get? .x5 = some c.tableOffset
  cursorReg : s.regs.get? .x6 = some cursor
  strideReg : s.regs.get? .x7 = some 352
  stateReg : s.regs.get? .x10 = some c.state
  queryReg : s.regs.get? .x12 = some c.query
  noneReg : s.regs.get? .x28 = some noneWord

private theorem prologue (c : Call) (headValue : Address) (headGrant : WordGrant c.env c.headWord headValue) :
    ∃ t, LoopEntry c t headValue ∧ t.mem = c.env.entry.mem ∧ Retired c.env.base c.env.entry
      [reading 0 (c.state + 928), reading 4 c.headWord, reading 8 c.queryWord, idle 10, idle 14] t := by
  let s1 := advance c.env c.env.entry 0 4 .x5 c.tableOffset
  let s2 := advance c.env s1 4 4 .x6 headValue
  let s3 := advance c.env s2 8 2 .x12 c.query
  let s4 := advance c.env s3 10 4 .x7 352
  let s5 := advance c.env s4 14 2 .x28 noneWord
  have initial := frame_refl c.env.footprint c.env.entry
  have f1 : Frame c.env.footprint c.env.entry s1 :=
    advance_frame c.env 0 4 initial _ _ (by simp [Scratch])
  have f2 : Frame c.env.footprint c.env.entry s2 :=
    advance_frame c.env 4 4 f1 _ _ (by simp [Scratch])
  have f3 : Frame c.env.footprint c.env.entry s3 :=
    advance_frame c.env 8 2 f2 _ _ (by simp [Scratch])
  have f4 : Frame c.env.footprint c.env.entry s4 :=
    advance_frame c.env 10 4 f3 _ _ (by simp [Scratch])
  have f5 : Frame c.env.footprint c.env.entry s5 :=
    advance_frame c.env 14 2 f4 _ _ (by simp [Scratch])
  have h1 : s1.regs.get? .PC = some (c.env.pc 4) := advance_read_pc _ _ _ _ _ _
  have h2 : s2.regs.get? .PC = some (c.env.pc 8) := advance_read_pc _ _ _ _ _ _
  have h3 : s3.regs.get? .PC = some (c.env.pc 10) := advance_read_pc _ _ _ _ _ _
  have h4 : s4.regs.get? .PC = some (c.env.pc 14) := advance_read_pc _ _ _ _ _ _
  have head1 : s1.regs.get? .x11 = some c.headWord := (f1.1 .x11 (by simp [Scratch])).symm.trans c.headReg
  have query2 : s2.regs.get? .x12 = some c.queryWord := by
    simp [s2, s1, advance, staged, put, Std.ExtDHashMap.get?_insert, c.queryReg]
  have step0 := retire_table c.env _ initial c.entryPC c.state c.tableOffset c.stateReg c.tableGrant
  have step1 := retire_head c.env s1 f1 h1 c.headWord headValue head1 (by simpa using headGrant)
  have step2 := retire_query c.env s2 f2 h2 c.queryWord c.query query2 (by simpa using c.queryGrant)
  have step3 := retire_stride c.env s3 f3 h3
  have step4 := retire_none c.env s4 f4 h4
  refine ⟨s5, ⟨f5, advance_read_pc _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, advance_read_dest _ _ _ _ _ _ (by decide)⟩, rfl, ?_⟩
  · simp [s5, s4, s3, s2, s1, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · simp [s5, s4, s3, s2, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · simp [s5, s4, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · simp [s5, s4, s3, s2, s1, advance, staged, put, Std.ExtDHashMap.get?_insert, c.stateReg]
  · simp [s5, s4, s3, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · have run := Retired.cons c.entryPC step0 (Retired.cons h1 step1 (Retired.cons h2 step2
      (Retired.cons h3 step3 (Retired.cons h4 step4 (.nil _)))))
    change Retired _ c.env.entry [observe c.env.entry 0, observe s1 4, observe s2 8,
      observe s3 10, observe s4 14] s5 at run
    simpa [observe, reading, idle, c.stateReg, head1, query2] using run

def loopPCs (query : Address) : List Slot → List Nat
  | [] => [16]
  | slot :: tail =>
    [16, 20, 24, 26, 30, 34] ++ if slot.id = query then [] else [38, 42] ++ loopPCs query tail

def slotEvents (c : Call) (slot : Slot) : List Event :=
  [idle 16, idle 20, idle 24, idle 26, reading 30 (c.slotAddress slot.index + 32), idle 34]

def loopEvents (c : Call) : List Slot → List Event
  | [] => [idle 16]
  | slot :: tail => slotEvents c slot ++ if slot.id = c.query then []
    else [reading 38 (c.slotAddress slot.index + 24), idle 42] ++ loopEvents c tail

private theorem activeSlot (c : Call) (s : RAMMachine) (slot : Slot)
    (entry : LoopEntry c s slot.index) (active : slot.index ≠ noneWord)
    (idGrant : WordGrant c.env (c.slotAddress slot.index + 32) slot.id) :
    ∃ t, Frame c.env.footprint c.env.entry t ∧
      t.regs.get? .PC = some (c.env.pc (if slot.id = c.query then 44 else 38)) ∧
      t.regs.get? .x6 = some (StreamAt.result c.tableOffset slot.index) ∧
      t.regs.get? .x29 = some (c.slotAddress slot.index) ∧
      t.regs.get? .x5 = some c.tableOffset ∧ t.regs.get? .x7 = some 352 ∧
      t.regs.get? .x10 = some c.state ∧ t.regs.get? .x12 = some c.query ∧
      t.regs.get? .x28 = some noneWord ∧ t.mem = s.mem ∧
      Retired c.env.base s (slotEvents c slot) t := by
  let s1 := branchAt c.env s 16 false
  let s2 := advance c.env s1 20 4 .x6 (slot.index * 352)
  let s3 := advance c.env s2 24 2 .x6 (StreamAt.result c.tableOffset slot.index)
  let s4 := advance c.env s3 26 4 .x29 (c.slotAddress slot.index)
  let s5 := advance c.env s4 30 4 .x30 slot.id
  let s6 := branchAt c.env s5 34 (decide (slot.id = c.query))
  have f1 : Frame c.env.footprint c.env.entry s1 := branch_frame c.env 16 false entry.frame
  have f2 : Frame c.env.footprint c.env.entry s2 := advance_frame c.env 20 4 f1 _ _ (by simp [Scratch])
  have f3 : Frame c.env.footprint c.env.entry s3 := advance_frame c.env 24 2 f2 _ _ (by simp [Scratch])
  have f4 : Frame c.env.footprint c.env.entry s4 := advance_frame c.env 26 4 f3 _ _ (by simp [Scratch])
  have f5 : Frame c.env.footprint c.env.entry s5 := advance_frame c.env 30 4 f4 _ _ (by simp [Scratch])
  have f6 : Frame c.env.footprint c.env.entry s6 := branch_frame c.env 34 _ f5
  have h1 : s1.regs.get? .PC = some (c.env.pc 20) := branch_pc _ _ _ _
  have h2 : s2.regs.get? .PC = some (c.env.pc 24) := advance_read_pc _ _ _ _ _ _
  have h3 : s3.regs.get? .PC = some (c.env.pc 26) := advance_read_pc _ _ _ _ _ _
  have h4 : s4.regs.get? .PC = some (c.env.pc 30) := advance_read_pc _ _ _ _ _ _
  have h5 : s5.regs.get? .PC = some (c.env.pc 34) := advance_read_pc _ _ _ _ _ _
  have cursor1 : s1.regs.get? .x6 = some slot.index :=
    (branch_read _ _ _ _ _ (by decide) (by decide)).trans entry.cursorReg
  have stride1 : s1.regs.get? .x7 = some 352 :=
    (branch_read _ _ _ _ _ (by decide) (by decide)).trans entry.strideReg
  have table2 : s2.regs.get? .x5 = some c.tableOffset := by
    simp [s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.tableReg]
  have state3 : s3.regs.get? .x10 = some c.state := by
    simp [s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.stateReg]
  have query5 : s5.regs.get? .x12 = some c.query := by
    simp [s5, s4, s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.queryReg]
  have step1 : (retireFetched executeSite).run s = .ok true s1 := by
    simpa only [active, decide_false] using retire_sentinel c.env s entry.frame entry.pc
      slot.index noneWord entry.cursorReg entry.noneReg
  have step2 := retire_multiply c.env s1 f1 h1 _ cursor1 stride1
  have step3 : (retireFetched executeSite).run s2 = .ok true s3 := by
    simpa only [s3, offset_eq] using retire_offset c.env s2 f2 h2
      (slot.index * 352) c.tableOffset (advance_read_dest _ _ _ _ _ _ (by decide)) table2
  have step4 := retire_pointer c.env s3 f3 h3 (StreamAt.result c.tableOffset slot.index) c.state
    (advance_read_dest _ _ _ _ _ _ (by decide)) state3
  have step5 := retire_id c.env s4 f4 h4 (c.slotAddress slot.index) slot.id
    (advance_read_dest _ _ _ _ _ _ (by decide)) idGrant
  have step6 := retire_match c.env s5 f5 h5 slot.id c.query (advance_read_dest _ _ _ _ _ _ (by decide)) query5
  have finalPC : s6.regs.get? .PC = some (c.env.pc (if slot.id = c.query then 44 else 38)) := by
    by_cases hit : slot.id = c.query <;> simpa only [s6, hit, decide_true, decide_false, if_true, if_false]
      using branch_pc c.env s5 34 (decide (slot.id = c.query))
  refine ⟨s6, f6, finalPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, s3, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.tableReg]
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.strideReg]
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.stateReg]
  · exact (branch_read _ _ _ _ _ (by decide) (by decide)).trans query5
  · rw [show s6 = branchAt c.env s5 34 (decide (slot.id = c.query)) from rfl, branch_read _ _ _ _ _ (by decide) (by decide)]
    simp [s5, s4, s3, s2, s1, branchAt, advance, staged, put, Std.ExtDHashMap.get?_insert, entry.noneReg]
  · cases equal : decide (slot.id = c.query) <;>
      simp [s6, equal, s5, s4, s3, s2, s1, branchAt, advance, staged, put]
  · have address4 : s4.regs.get? .x29 = some (c.slotAddress slot.index) :=
      advance_read_dest _ _ _ _ _ _ (by decide)
    have run := Retired.cons entry.pc step1 (Retired.cons h1 step2 (Retired.cons h2 step3
      (Retired.cons h3 step4 (Retired.cons h4 step5 (Retired.cons h5 step6 (.nil _))))))
    change Retired _ s [observe s 16, observe s1 20, observe s2 24, observe s3 26,
      observe s4 30, observe s5 34] s6 at run
    simpa [observe, slotEvents, idle, reading, address4] using run

private theorem scan (c : Call) (table : Table) (count : Nat) (slots : List Slot)
    (links : Links table count slots)
    (grantID : ∀ index, index.toNat < count →
      WordGrant c.env (c.slotAddress index + 32) (table.id index))
    (grantNext : ∀ index, index.toNat < count →
      WordGrant c.env (c.slotAddress index + 24) (table.next index))
    (s : RAMMachine) (entry : LoopEntry c s (head slots)) :
    ∃ t, Frame c.env.footprint c.env.entry t ∧ t.regs.get? .PC = some (c.env.pc 44) ∧
      t.regs.get? .x6 = some (result c.tableOffset c.query slots) ∧ t.mem = s.mem ∧
      Retired c.env.base s (loopEvents c slots) t := by
  induction links generalizing s with
  | empty =>
    let t := branchAt c.env s 16 true
    have step : (retireFetched executeSite).run s = .ok true t := by
      simpa only [t, decide_true] using retire_sentinel c.env s entry.frame entry.pc
        noneWord noneWord entry.cursorReg entry.noneReg
    exact ⟨t, branch_frame c.env 16 true entry.frame, branch_pc _ _ _ _,
      (branch_read _ _ _ _ _ (by decide) (by decide)).trans entry.cursorReg, rfl, .cons entry.pc step (.nil _)⟩
  | @cons slot tail bound active idAt nextAt _ ih =>
    have idGrant : WordGrant c.env (c.slotAddress slot.index + 32) slot.id := idAt ▸ grantID slot.index bound
    obtain ⟨t, framed, pc, cursor, address, tableReg, strideReg, stateReg, queryReg, noneReg, mem, run⟩ :=
      activeSlot c s slot entry active idGrant
    by_cases found : slot.id = c.query
    · simp only [found, if_true] at pc
      refine ⟨t, framed, pc, ?_, mem, ?_⟩
      · simpa [result, first, found] using cursor
      · simpa only [loopEvents, found, if_true, List.append_nil] using run
    · simp only [found, if_false] at pc
      let loaded := advance c.env t 38 4 .x6 (head tail)
      let continued := jumpBack c.env loaded
      have nextGrant : WordGrant c.env (c.slotAddress slot.index + 24) (head tail) := nextAt ▸ grantNext slot.index bound
      have stepNext := retire_next c.env t framed pc (c.slotAddress slot.index) (head tail) address nextGrant
      have loadedFrame : Frame c.env.footprint c.env.entry loaded :=
        advance_frame c.env 38 4 framed _ _ (by simp [Scratch])
      have loadedPC : loaded.regs.get? .PC = some (c.env.pc 42) := advance_read_pc _ _ _ _ _ _
      have stepJump := retire_jump c.env loaded loadedFrame loadedPC
      have continuedEntry : LoopEntry c continued (head tail) := by
        refine ⟨jump_frame c.env loadedFrame, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          rw [show continued = jumpBack c.env loaded from rfl, jump_read _ _ _ (by decide) (by decide)]
          simp [loaded, advance, staged, put, Std.ExtDHashMap.get?_insert,
            tableReg, strideReg, stateReg, queryReg, noneReg]
      obtain ⟨endState, unchanged, atExit, output, unchangedMem, suffixRun⟩ := ih continued continuedEntry
      refine ⟨endState, unchanged, atExit, ?_, unchangedMem.trans mem, ?_⟩
      · simpa [result, first, found] using output
      · simp only [loopEvents, found, if_false]
        have continued := Retired.cons pc stepNext (Retired.cons loadedPC stepJump suffixRun)
        exact run.append (by simpa [observe, reading, idle, address] using continued)

private theorem epilogue (c : Call) (s : RAMMachine) (value : Address)
    (frame : Frame c.env.footprint c.env.entry s) (pc : s.regs.get? .PC = some (c.env.pc 44))
    (cursor : s.regs.get? .x6 = some value) :
    ∃ t, t.regs.get? .PC = some c.resume ∧ t.regs.get? .x10 = some 0 ∧
      Frame c.env.footprint c.env.entry t ∧
      t.mem = (Quic.RISCV64.WordRAM.patchWord s c.physical value).mem ∧
      Retired c.env.base s [writing 44 c.output, idle 48, idle 50] t := by
  let stage := staged c.env s 44 4
  let stored := Quic.RISCV64.WordRAM.patchWord stage c.physical value
  let s1 := put stored .PC (c.env.pc 48)
  let s2 := advance c.env s1 48 2 .x10 0
  let ret := staged c.env s2 50 2
  let t := put (put ret .nextPC c.resume) .PC c.resume
  have frameStage := stage_frame c.env 44 4 frame
  have pointer : stage.regs.get? .x13 = some c.output :=
    (frameStage.1 .x13 (by simp [Scratch])).symm.trans c.outputReg
  have storeValue : stage.regs.get? .x6 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans cursor
  have access := c.env.platform.write frameStage c.outputGrant
  have store := store_result_mapped stage c.output c.physical value access c.outputAligned pointer storeValue
  have storedReg : stored.regs = stage.regs := by
    simp [stored, Quic.RISCV64.WordRAM.patchWord, patchRAM,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  have storedNext : stored.regs.get? .nextPC = some (c.env.pc 48) := by
    rw [storedReg]
    exact (read_put s .nextPC _).trans (congrArg some (pc_add c.env 44 4))
  have step1 := c.env.retire (44, .full 0x0066b023, .STORE (0, r 6, r 13, 8))
    (by simp [instructions]) (by decide) frame pc store storedNext
  have s1Frame : Frame c.env.footprint c.env.entry s1 :=
    frame_trans (frame_trans frameStage (frame_store _ _ _ _ c.separate))
      (frame_put _ _ _ _ (by simp [Scratch]))
  have s1PC : s1.regs.get? .PC = some (c.env.pc 48) := read_put _ _ _
  have step2 := retire_status c.env s1 s1Frame s1PC
  have s2Frame : Frame c.env.footprint c.env.entry s2 := advance_frame c.env 48 2 s1Frame _ _ (by simp [Scratch])
  have s2PC : s2.regs.get? .PC = some (c.env.pc 50) := advance_read_pc _ _ _ _ _ _
  have retFrame := stage_frame c.env 50 2 s2Frame
  have retLink : ret.regs.get? .x1 = some c.resume :=
    (retFrame.1 .x1 (by simp [Scratch])).symm.trans c.resumeReg
  have retNext : ret.regs.get? .nextPC = some (c.env.pc 50 + 2) := read_put _ _ _
  have jump := run_link_return ret c.resume (c.env.pc 50 + 2) retLink retNext c.resumeAligned
    (zca_enabled ret (c.env.misaOf retFrame)) (c.env.landing retFrame)
  have step3 := c.env.retire (50, .compressed 0x8082, .C_JR (r 1))
    (by simp [instructions]) (by decide) s2Frame s2PC jump (read_put _ _ _)
  have tFrame : Frame c.env.footprint c.env.entry t :=
    frame_trans (frame_trans retFrame (frame_put _ _ _ _ (by simp [Scratch])))
      (frame_put _ _ _ _ (by simp [Scratch]))
  have outReg : s.regs.get? .x13 = some c.output := (frame.1 .x13 (by simp [Scratch])).symm.trans c.outputReg
  have run := Retired.cons pc step1 (Retired.cons s1PC step2 (Retired.cons s2PC step3 (.nil _)))
  refine ⟨t, read_put _ _ _, ?_, tFrame, ?_, ?_⟩
  · simp [t, ret, s2, advance, staged, put, Std.ExtDHashMap.get?_insert]
  · simp [t, ret, s2, s1, stored, stage, advance, staged, put, Quic.RISCV64.WordRAM.patchWord, patchRAM,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

  · simpa [observe, writing, idle, outReg] using run

private theorem loopEvents_pcs (c : Call) (slots : List Slot) :
    (loopEvents c slots).map Prod.fst = loopPCs c.query slots := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    by_cases hit : slot.id = c.query <;>
      simp [loopEvents, loopPCs, slotEvents, idle, reading, hit, ih]

private theorem reads_append (left right : List Event) : reads (left ++ right) = reads left ++ reads right :=
  List.flatMap_append

private theorem writes_append (left right : List Event) : writes (left ++ right) = writes left ++ writes right :=
  List.flatMap_append

private theorem loopEvents_reads (c : Call) (slots : List Slot) :
    reads (loopEvents c slots) = scanWords c.state c.tableOffset c.query slots := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    by_cases hit : slot.id = c.query
    · simp [loopEvents, slotEvents, scanWords, reads, idle, reading, hit, Call.slotAddress]
    · rw [loopEvents, if_neg hit, reads_append, reads_append, ih]
      simp [slotEvents, scanWords, reads, idle, reading, hit, Call.slotAddress]

private theorem loopEvents_writes (c : Call) (slots : List Slot) :
    writes (loopEvents c slots) = [] := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    by_cases hit : slot.id = c.query
    · simp [loopEvents, slotEvents, writes, idle, reading, hit]
    · rw [loopEvents, if_neg hit, writes_append, writes_append, ih]
      simp [slotEvents, writes, idle, reading]

private theorem loopPCs_reference (id : Address) (slots : List Slot) :
    loopPCs id slots = (visits id slots).flatMap (fun v => perSlotPCs .linuxRV v.hit) ++
      (if (first id slots).isNone then sentinelPCs .linuxRV else []) := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    by_cases hit : slot.id = id <;> simp [loopPCs, visits, first, hit, perSlotPCs] at * <;> assumption

theorem runLeaf_correct (c : Call) (table : Table) (count : Nat) (slots : List Slot)
    (valid : Valid table count slots)
    (headGrant : WordGrant c.env c.headWord (head slots))
    (grantID : ∀ index, index.toNat < count →
      WordGrant c.env (c.slotAddress index + 32) (table.id index))
    (grantNext : ∀ index, index.toNat < count →
      WordGrant c.env (c.slotAddress index + 24) (table.next index)) :
    ∃ t path, t.regs.get? .PC = some c.resume ∧ t.regs.get? .x10 = some 0 ∧
      Frame c.env.footprint c.env.entry t ∧
      t.mem = (Quic.RISCV64.WordRAM.patchWord c.env.entry c.physical (result c.tableOffset c.query slots)).mem ∧
      path.map Prod.fst = pathPCs .linuxRV c.query slots ∧ path.length ≤ 9 * slots.length + 10 ∧
      reads path = [(c.state + 928,8),(c.headWord,8),(c.queryWord,8)] ++
        scanWords c.state c.tableOffset c.query slots ∧ writes path = [(c.output,8)] ∧
      Retired c.env.base c.env.entry path t := by
  obtain ⟨start, entry, preMem, pre⟩ := prologue c (head slots) headGrant
  obtain ⟨found, frame, pc, cursor, loopMem, loop⟩ := scan c table count slots valid.linked grantID grantNext start entry
  obtain ⟨t, finishPC, status, finishFrame, output, post⟩ := epilogue c found _ frame pc cursor
  let path := [reading 0 (c.state + 928), reading 4 c.headWord, reading 8 c.queryWord, idle 10, idle 14] ++
    loopEvents c slots ++ [writing 44 c.output, idle 48, idle 50]
  have pathExact : path.map Prod.fst = pathPCs .linuxRV c.query slots := by
    unfold path pathPCs
    rw [List.map_append, List.map_append, loopEvents_pcs, loopPCs_reference]
    rfl
  have same := loopMem.trans preMem
  have bounded : path.length ≤ 9 * slots.length + 10 := by
    have lengths := congrArg List.length pathExact
    rw [List.length_map] at lengths
    rw [lengths]
    exact path_bound .linuxRV _ _
  refine ⟨t, path, finishPC, status, finishFrame, ?_, pathExact, bounded, ?_, ?_, (pre.append loop).append post⟩
  · rw [output]
    simp [Quic.RISCV64.WordRAM.patchWord, patchRAM, same,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  · unfold path
    rw [reads_append, reads_append, loopEvents_reads]
    simp [reads, reading, writing, idle]
  · unfold path
    rw [writes_append, writes_append, loopEvents_writes]
    rfl

end Quic.StreamFind.RISCV64
