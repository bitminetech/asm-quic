import Proofs.QuicV3RISCV64Byte

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

open Quic.Vget (tagWidth Word)
private theorem widthWord (b : BitVec 8) :
    (1#64 <<< ((((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat) % 64)) = BitVec.ofNat 64 (tagWidth b) := by
  have h := b.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : b.toNat / 2^6 < 64)]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]


theorem at20 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 20))
    {x : Address} (hx : s.regs.get? .x13 = some x) :
    Route c s [ev c.g.d.a 20] (write c s 24 .x14 (x >>> (6 : Nat))) ∧
      Kept c (write c s 24 .x14 (x >>> (6 : Nat))) := by
  let q := phase c s 24
  have rx : (rX_bits (.Regidx 13)).run q = .ok x q := by
    have got : q.regs.get? .x13 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x13 _ got]
  refine quiet (i := 20) (j := 6) (fall := 24) (r := .x14) (op := .SHIFTIOP (6,.Regidx 13,.Regidx 14,.SRLI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_SHIFTIOP 6 (.Regidx 13) (.Regidx 14) .SRLI).run q = _
  simp only [execute_SHIFTIOP,run_bind,run_pure,rx]
  all_goals rfl

theorem at26 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 26))
    {x : Address} (hx : s.regs.get? .x16 = some x)
    {y : Address} (hy : s.regs.get? .x14 = some y) :
    Route c s [ev c.g.d.a 26] (write c s 30 .x14 (x <<< (y.toNat % 64))) ∧
      Kept c (write c s 30 .x14 (x <<< (y.toNat % 64))) := by
  let q := phase c s 30
  have rx : (rX_bits (.Regidx 16)).run q = .ok x q := by
    have got : q.regs.get? .x16 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x16 _ got]
  have ry : (rX_bits (.Regidx 14)).run q = .ok y q := by
    have got : q.regs.get? .x14 = some y := (read_put_other _ _ _ _ (by decide)).trans hy
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x14 _ got]
  refine quiet (i := 26) (j := 8) (fall := 30) (r := .x14) (op := .RTYPE (.Regidx 14,.Regidx 16,.Regidx 14,.SLL))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_RTYPE (.Regidx 14) (.Regidx 16) (.Regidx 14) .SLL).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rx,ry]
  all_goals rfl

theorem at30 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 30))
    {x : Address} (hx : s.regs.get? .x11 = some x)
    {y : Address} (hy : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 30] (write c s 34 .x15 (x-y)) ∧
      Kept c (write c s 34 .x15 (x-y)) := by
  let q := phase c s 34
  have rx : (rX_bits (.Regidx 11)).run q = .ok x q := by
    have got : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ got]
  have ry : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans hy
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  refine quiet (i := 30) (j := 9) (fall := 34) (r := .x15) (op := .RTYPE (.Regidx 5,.Regidx 11,.Regidx 15,.SUB))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_RTYPE (.Regidx 5) (.Regidx 11) (.Regidx 15) .SUB).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rx,ry]
  all_goals rfl

structure Selected (c : Call) (s : RAMMachine) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  first : s.regs.get? .x13 = some ((inputByte c i).zeroExtend 64)
  span : s.regs.get? .x14 = some (num (width c i))
  avail : s.regs.get? .x15 = some (num c.g.d.a.stop - num i)

theorem select (h : Loop c s vs k i) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 20))
    (byte : s.regs.get? .x13 = some ((inputByte c i).zeroExtend 64)) :
    ∃ t, Route c s [ev c.g.d.a 20,ev c.g.d.a 24,ev c.g.d.a 26,ev c.g.d.a 30] t ∧ Selected c t vs k i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 34) := by
  let b := inputByte c i
  let x := b.zeroExtend 64
  let q := write c s 24 .x14 (x >>> (6 : Nat))
  let u := write c q 26 .x16 1
  let v := write c u 30 .x14 (num (width c i))
  let t := write c v 34 .x15 (num c.g.d.a.stop - num i)
  have one := at20 h.kept pc byte
  have two : Route c q [ev c.g.d.a 24] u ∧ Kept c u := by
    refine quiet (i := 24) (j := 7) (fall := 26) (r := .x16) (op := .C_LI (1,.Regidx 16))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch])
      (read_put _ _ _) one.2 ?_
    rfl
  have three : Route c u [ev c.g.d.a 26] v ∧ Kept c v := by
    have lhs : u.regs.get? .x16 = some 1 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have rhs : u.regs.get? .x14 = some (x >>> (6 : Nat)) := by
      simp (disch := decide) only [u,q,write,phase,setReg,read_put_other,read_put]
    have e := at26 two.2 (read_put _ _ _) lhs rhs
    have eq : 1#64 <<< ((x >>> (6 : Nat)).toNat % 64) = num (width c i) := widthWord b
    erw [eq] at e
    exact e
  have four : Route c v [ev c.g.d.a 30] t ∧ Kept c t := by
    refine at30 three.2 (read_put _ _ _) ?_ ?_
    all_goals simp (disch := decide) only [v,u,q,write,phase,setReg,read_put_other,h.stop,h.pos]
  refine ⟨t,((one.1.append two.1).append three.1).append four.1,
    ⟨⟨⟨four.2,h.written⟩,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [t,v,u,q,write,phase,setReg,read_put_other,read_put,
    h.packet,h.stop,h.output,h.left,h.pos,byte]

end Quic.V3.RVBody
