import Proofs.QuicV2RISCV64Step

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

def hop (g : Guest) (m : RAMMachine) (fall dest : Nat) := go g (phase g m fall) dest

theorem Safe.goTo (f : Safe g m) (i : Nat) : Safe g (go g m i) :=
  (f.phaseAt i).set _ _ (by decide) (by decide)
theorem Safe.hopTo (f : Safe g m) (fall dest : Nat) : Safe g (hop g m fall dest) :=
  (f.phaseAt fall).goTo dest

theorem run44Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 44)
    (ea : m.regs.get? .x10 = some x)
    (taken : x ≠ 0#64) :
    Chain g m [bare g.key 44] (hop g m 46 156) := by
  let q := phase g m 46
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 20 (by decide) rfl (by decide) (by decide) 46 rfl (spot g 156)
    (t := put q .nextPC (spot g 156))
  · have staged : q.regs.get? .PC = some (spot g 44) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 44 + sign_extend (m := 64) (112 : BitVec 13) = spot g 156 := by
      change g.base + 44#64 + (112#64) = g.base + 156#64
      bv_omega
    have permit := permit_jump q (spot g 156) (h.even 78 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (112) (rx 0) (rx 10) .BNE).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : (x == 0#64) = false := by simp [taken]
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run44Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 44)
    (ea : m.regs.get? .x10 = some x)
    (taken : ¬ (x ≠ 0#64)) :
    Chain g m [bare g.key 44] (go g m 46) := by
  let q := phase g m 46
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 20 (by decide) rfl (by decide) (by decide) 46 rfl (spot g 46)
    (t := q)
  · change (execute_BTYPE (112) (rx 0) (rx 10) .BNE).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : x = 0#64 := Classical.byContradiction taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run56Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 56)
    (ea : m.regs.get? .x10 = some x) (eb : m.regs.get? .x11 = some y)
    (taken : y.toNat ≤ x.toNat) :
    Chain g m [bare g.key 56] (hop g m 60 128) := by
  let q := phase g m 60
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 25 (by decide) rfl (by decide) (by decide) 60 rfl (spot g 128)
    (t := put q .nextPC (spot g 128))
  · have staged : q.regs.get? .PC = some (spot g 56) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 56 + sign_extend (m := 64) (72 : BitVec 13) = spot g 128 := by
      change g.base + 56#64 + (72#64) = g.base + 128#64
      bv_omega
    have permit := permit_jump q (spot g 128) (h.even 64 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (72) (rx 11) (rx 10) .BGEU).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x11 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zKzJ_u x y = true := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run56Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 56)
    (ea : m.regs.get? .x10 = some x) (eb : m.regs.get? .x11 = some y)
    (taken : ¬ (y.toNat ≤ x.toNat)) :
    Chain g m [bare g.key 56] (go g m 60) := by
  let q := phase g m 60
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 25 (by decide) rfl (by decide) (by decide) 60 rfl (spot g 60)
    (t := q)
  · change (execute_BTYPE (72) (rx 11) (rx 10) .BGEU).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x11 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zKzJ_u x y = false := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run68Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 68)
    (ea : m.regs.get? .x14 = some x) (eb : m.regs.get? .x13 = some y)
    (taken : y.toNat ≤ x.toNat) :
    Chain g m [bare g.key 68] (hop g m 72 74) := by
  let q := phase g m 72
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 29 (by decide) rfl (by decide) (by decide) 72 rfl (spot g 74)
    (t := put q .nextPC (spot g 74))
  · have staged : q.regs.get? .PC = some (spot g 68) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 68 + sign_extend (m := 64) (6 : BitVec 13) = spot g 74 := by
      change g.base + 68#64 + (6#64) = g.base + 74#64
      bv_omega
    have permit := permit_jump q (spot g 74) (h.even 37 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (6) (rx 13) (rx 14) .BGEU).run q = _
    have left := x14 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x13 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zKzJ_u x y = true := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run68Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 68)
    (ea : m.regs.get? .x14 = some x) (eb : m.regs.get? .x13 = some y)
    (taken : ¬ (y.toNat ≤ x.toNat)) :
    Chain g m [bare g.key 68] (go g m 72) := by
  let q := phase g m 72
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 29 (by decide) rfl (by decide) (by decide) 72 rfl (spot g 72)
    (t := q)
  · change (execute_BTYPE (6) (rx 13) (rx 14) .BGEU).run q = _
    have left := x14 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x13 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zKzJ_u x y = false := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run98Taken {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 98)
    (ea : m.regs.get? .x15 = some x) (eb : m.regs.get? .x13 = some y)
    (taken : x.toNat < y.toNat) :
    Chain g m [bare g.key 98] (hop g m 102 80) := by
  let q := phase g m 102
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 39 (by decide) rfl (by decide) (by decide) 102 rfl (spot g 80)
    (t := put q .nextPC (spot g 80))
  · have staged : q.regs.get? .PC = some (spot g 98) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 98 + sign_extend (m := 64) (-18 : BitVec 13) = spot g 80 := by
      change g.base + 98#64 + (-18#64) = g.base + 80#64
      bv_omega
    have permit := permit_jump q (spot g 80) (h.even 40 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (-18) (rx 13) (rx 15) .BLTU).run q = _
    have left := x15 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x13 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zI_u x y = true := by
      simp [zopz0zI_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run98Fall {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 98)
    (ea : m.regs.get? .x15 = some x) (eb : m.regs.get? .x13 = some y)
    (taken : ¬ (x.toNat < y.toNat)) :
    Chain g m [bare g.key 98] (go g m 102) := by
  let q := phase g m 102
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 39 (by decide) rfl (by decide) (by decide) 102 rfl (spot g 102)
    (t := q)
  · change (execute_BTYPE (-18) (rx 13) (rx 15) .BLTU).run q = _
    have left := x15 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right := x13 (m := q) ((read_put_other _ _ _ _ (by decide)).trans eb)
    have less : zopz0zI_u x y = false := by
      simp [zopz0zI_u,Sail.BitVec.toNatInt]
      omega
    simp only [execute_BTYPE,run_bind,run_pure,left,right,less,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run116Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 116)
    (ea : m.regs.get? .x10 = some x)
    (taken : x ≠ 0#64) :
    Chain g m [bare g.key 116] (hop g m 118 128) := by
  let q := phase g m 118
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 44 (by decide) rfl (by decide) (by decide) 118 rfl (spot g 128)
    (t := put q .nextPC (spot g 128))
  · have staged : q.regs.get? .PC = some (spot g 116) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 116 + sign_extend (m := 64) (12 : BitVec 13) = spot g 128 := by
      change g.base + 116#64 + (12#64) = g.base + 128#64
      bv_omega
    have permit := permit_jump q (spot g 128) (h.even 64 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (12) (rx 0) (rx 10) .BNE).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : (x == 0#64) = false := by simp [taken]
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run116Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 116)
    (ea : m.regs.get? .x10 = some x)
    (taken : ¬ (x ≠ 0#64)) :
    Chain g m [bare g.key 116] (go g m 118) := by
  let q := phase g m 118
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 44 (by decide) rfl (by decide) (by decide) 118 rfl (spot g 118)
    (t := q)
  · change (execute_BTYPE (12) (rx 0) (rx 10) .BNE).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : x = 0#64 := Classical.byContradiction taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run126Taken (h : Grants g) (f : Frame g m) (pc : At g m 126) :
    Chain g m [bare g.key 126] (hop g m 128 132) := by
  let q := phase g m 128
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 49 (by decide) rfl (by decide) (by decide) 128 rfl (spot g 132)
    (t := put q .nextPC (spot g 132))
  · have staged : q.regs.get? .PC = some (spot g 126) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 126 + sign_extend (m := 64) (6 : BitVec 21) = spot g 132 := by
      change g.base + 126#64 + (6#64) = g.base + 132#64
      bv_omega
    have permit := permit_jump q (spot g 132) (h.even 66 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_JAL (6) (rx 0)).run q = _
    have next : q.regs.get? .nextPC = some (spot g 128) := read_put _ _ _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact read_put _ _ _

theorem run132Taken {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 132)
    (ea : m.regs.get? .x10 = some x)
    (taken : x = 0#64) :
    Chain g m [bare g.key 132] (hop g m 134 154) := by
  let q := phase g m 134
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 52 (by decide) rfl (by decide) (by decide) 134 rfl (spot g 154)
    (t := put q .nextPC (spot g 154))
  · have staged : q.regs.get? .PC = some (spot g 132) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 132 + sign_extend (m := 64) (22 : BitVec 13) = spot g 154 := by
      change g.base + 132#64 + (22#64) = g.base + 154#64
      bv_omega
    have permit := permit_jump q (spot g 154) (h.even 77 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_BTYPE (22) (rx 0) (rx 10) .BEQ).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : x = 0#64 := taken
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · exact read_put _ _ _

theorem run132Fall {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 132)
    (ea : m.regs.get? .x10 = some x)
    (taken : ¬ (x = 0#64)) :
    Chain g m [bare g.key 132] (go g m 134) := by
  let q := phase g m 134
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 52 (by decide) rfl (by decide) (by decide) 134 rfl (spot g 134)
    (t := q)
  · change (execute_BTYPE (22) (rx 0) (rx 10) .BEQ).run q = _
    have left := x10 (m := q) ((read_put_other _ _ _ _ (by decide)).trans ea)
    have right : (rX_bits (rx 0)).run q = .ok 0#64 q := rfl
    have equal : (x == 0#64) = false := by simp [taken]
    simp only [execute_BTYPE,run_bind,run_pure,left,right,equal,bne,beq_self_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    all_goals rfl
  · exact read_put _ _ _

theorem run152Taken (h : Grants g) (f : Frame g m) (pc : At g m 152) :
    Chain g m [bare g.key 152] (hop g m 154 156) := by
  let q := phase g m 154
  refine .next pc (by decide) (by decide) rfl ?_ (.done _)
  apply ret h f pc 58 (by decide) rfl (by decide) (by decide) 154 rfl (spot g 156)
    (t := put q .nextPC (spot g 156))
  · have staged : q.regs.get? .PC = some (spot g 152) := (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : spot g 152 + sign_extend (m := 64) (4 : BitVec 21) = spot g 156 := by
      change g.base + 152#64 + (4#64) = g.base + 156#64
      bv_omega
    have permit := permit_jump q (spot g 156) (h.even 78 (by decide))
      (h.zca q (f.set _ _ (by decide)))
    change (execute_JAL (4) (rx 0)).run q = _
    have next : q.regs.get? .nextPC = some (spot g 154) := read_put _ _ _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact read_put _ _ _

end Quic.V2.RISCV64
