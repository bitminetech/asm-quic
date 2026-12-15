import Proofs.QuicDropSpaceRecordsRISCV64Step

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

def hop (g : Guest) (m : RAMMachine) (fall dest : Nat) := go g (phase g m fall) dest

theorem Safe.goTo (f : Safe g m) (i : Nat) : Safe g (go g m i) :=
  (f.phaseAt i).set _ _ (by decide) (by decide)
theorem Safe.hopTo (f : Safe g m) (fall dest : Nat) : Safe g (hop g m fall dest) :=
  (f.phaseAt fall).goTo dest

theorem run48Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 48)
    (ea : m.regs.get? .x19 = some x) (eb : m.regs.get? .x5 = some y)
    (taken : y.toNat ≤ x.toNat) :
    Chain g m [bare g.key 48] (hop g m 52 164) := by
  let q := phase g m 52
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 21 (by decide) rfl (by decide) (by decide) 52 rfl (spot g 164)
    (t := put q .nextPC (spot g 164))
  · have staged : q.regs.get? .PC = some (spot g 48) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 48 + sign_extend (m := 64) (116 : BitVec 13) = spot g 164 := by
      change g.base + 48#64 + (116#64) = g.base + 164#64
      bv_omega
    have permit := permit_jump q (spot g 164) (h.even 82 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (116) (rx 5) (rx 19) .BGEU).run q = _
    have left := x19 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : zopz0zKzJ_u x y = true := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run48Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 48)
    (ea : m.regs.get? .x19 = some x) (eb : m.regs.get? .x5 = some y)
    (taken : ¬ (y.toNat ≤ x.toNat)) :
    Chain g m [bare g.key 48] (go g m 52) := by
  let q := phase g m 52
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 21 (by decide) rfl (by decide) (by decide) 52 rfl (spot g 52)
    (t := q)
  · change (execute_BTYPE (116) (rx 5) (rx 19) .BGEU).run q = _
    have left := x19 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : zopz0zKzJ_u x y = false := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run84Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 84)
    (ea : m.regs.get? .x5 = some x)
    (taken : x = 0#64) :
    Chain g m [bare g.key 84] (hop g m 88 40) := by
  let q := phase g m 88
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 34 (by decide) rfl (by decide) (by decide) 88 rfl (spot g 40)
    (t := put q .nextPC (spot g 40))
  · have staged : q.regs.get? .PC = some (spot g 84) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 84 + sign_extend (m := 64) (-44 : BitVec 13) = spot g 40 := by
      change g.base + 84#64 + (-44#64) = g.base + 40#64
      bv_omega
    have permit := permit_jump q (spot g 40) (h.even 20 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (-44) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = true := by
      rw [beq_iff_eq]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run84Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 84)
    (ea : m.regs.get? .x5 = some x)
    (taken : ¬ (x = 0#64)) :
    Chain g m [bare g.key 84] (go g m 88) := by
  let q := phase g m 88
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 34 (by decide) rfl (by decide) (by decide) 88 rfl (spot g 88)
    (t := q)
  · change (execute_BTYPE (-44) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run96Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 96)
    (ea : m.regs.get? .x5 = some x) (eb : m.regs.get? .x18 = some y)
    (taken : x ≠ y) :
    Chain g m [bare g.key 96] (hop g m 100 40) := by
  let q := phase g m 100
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 37 (by decide) rfl (by decide) (by decide) 100 rfl (spot g 40)
    (t := put q .nextPC (spot g 40))
  · have staged : q.regs.get? .PC = some (spot g 96) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 96 + sign_extend (m := 64) (-56 : BitVec 13) = spot g 40 := by
      change g.base + 96#64 + (-56#64) = g.base + 40#64
      bv_omega
    have permit := permit_jump q (spot g 40) (h.even 20 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (-56) (rx 18) (rx 5) .BNE).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x18 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : (x == y) = false := by
      rw [beq_eq_false_iff_ne]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run96Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 96)
    (ea : m.regs.get? .x5 = some x) (eb : m.regs.get? .x18 = some y)
    (taken : ¬ (x ≠ y)) :
    Chain g m [bare g.key 96] (go g m 100) := by
  let q := phase g m 100
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 37 (by decide) rfl (by decide) (by decide) 100 rfl (spot g 100)
    (t := q)
  · change (execute_BTYPE (-56) (rx 18) (rx 5) .BNE).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x18 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : (x == y) = true := by
      rw [beq_iff_eq]
      exact Classical.byContradiction taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run124Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 124)
    (ea : m.regs.get? .x5 = some x)
    (taken : x = 0#64) :
    Chain g m [bare g.key 124] (hop g m 128 40) := by
  let q := phase g m 128
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 45 (by decide) rfl (by decide) (by decide) 128 rfl (spot g 40)
    (t := put q .nextPC (spot g 40))
  · have staged : q.regs.get? .PC = some (spot g 124) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 124 + sign_extend (m := 64) (-84 : BitVec 13) = spot g 40 := by
      change g.base + 124#64 + (-84#64) = g.base + 40#64
      bv_omega
    have permit := permit_jump q (spot g 40) (h.even 20 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (-84) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = true := by
      rw [beq_iff_eq]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run124Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 124)
    (ea : m.regs.get? .x5 = some x)
    (taken : ¬ (x = 0#64)) :
    Chain g m [bare g.key 124] (go g m 128) := by
  let q := phase g m 128
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 45 (by decide) rfl (by decide) (by decide) 128 rfl (spot g 128)
    (t := q)
  · change (execute_BTYPE (-84) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run148Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 148)
    (ea : m.regs.get? .x7 = some x) (eb : m.regs.get? .x5 = some y)
    (taken : y.toNat ≤ x.toNat) :
    Chain g m [bare g.key 148] (hop g m 152 154) := by
  let q := phase g m 152
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 52 (by decide) rfl (by decide) (by decide) 152 rfl (spot g 154)
    (t := put q .nextPC (spot g 154))
  · have staged : q.regs.get? .PC = some (spot g 148) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 148 + sign_extend (m := 64) (6 : BitVec 13) = spot g 154 := by
      change g.base + 148#64 + (6#64) = g.base + 154#64
      bv_omega
    have permit := permit_jump q (spot g 154) (h.even 77 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (6) (rx 5) (rx 7) .BGEU).run q = _
    have left := x7 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : zopz0zKzJ_u x y = true := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run148Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 148)
    (ea : m.regs.get? .x7 = some x) (eb : m.regs.get? .x5 = some y)
    (taken : ¬ (y.toNat ≤ x.toNat)) :
    Chain g m [bare g.key 148] (go g m 152) := by
  let q := phase g m 152
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 52 (by decide) rfl (by decide) (by decide) 152 rfl (spot g 152)
    (t := q)
  · change (execute_BTYPE (6) (rx 5) (rx 7) .BGEU).run q = _
    have left := x7 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have check : zopz0zKzJ_u x y = false := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run162Taken (h : Grants g) (f : Frame g m) (pc : At g m 162) :
    Chain g m [bare g.key 162] (hop g m 164 40) := by
  let q := phase g m 164
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 56 (by decide) rfl (by decide) (by decide) 164 rfl (spot g 40)
    (t := put q .nextPC (spot g 40))
  · have staged : q.regs.get? .PC = some (spot g 162) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 162 + sign_extend (m := 64) (-122 : BitVec 21) = spot g 40 := by
      change g.base + 162#64 + (-122#64) = g.base + 40#64
      bv_omega
    have permit := permit_jump q (spot g 40) (h.even 20 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_JAL (-122) (rx 0)).run q = _
    have next : q.regs.get? .nextPC = some (spot g 164) := read_put _ _ _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact read_put _ _ _

theorem run192Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 192)
    (ea : m.regs.get? .x5 = some x)
    (taken : x = 0#64) :
    Chain g m [bare g.key 192] (hop g m 196 214) := by
  let q := phase g m 196
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 67 (by decide) rfl (by decide) (by decide) 196 rfl (spot g 214)
    (t := put q .nextPC (spot g 214))
  · have staged : q.regs.get? .PC = some (spot g 192) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 192 + sign_extend (m := 64) (22 : BitVec 13) = spot g 214 := by
      change g.base + 192#64 + (22#64) = g.base + 214#64
      bv_omega
    have permit := permit_jump q (spot g 214) (h.even 107 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (22) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = true := by
      rw [beq_iff_eq]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run192Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 192)
    (ea : m.regs.get? .x5 = some x)
    (taken : ¬ (x = 0#64)) :
    Chain g m [bare g.key 192] (go g m 196) := by
  let q := phase g m 196
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 67 (by decide) rfl (by decide) (by decide) 196 rfl (spot g 196)
    (t := q)
  · change (execute_BTYPE (22) (rx 0) (rx 5) .BEQ).run q = _
    have left := x5 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have check : (x == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      exact taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,check,bne,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _


end Quic.DropSpaceRecords.RISCV64
