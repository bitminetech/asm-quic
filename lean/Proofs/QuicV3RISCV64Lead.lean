import Proofs.QuicV3RISCV64Room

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

open Quic.Vget (firstPayload Word)

theorem at38 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 38))
    {x : Address} (hx : s.regs.get? .x14 = some x)
    {y : Address} (hy : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 38] (write c s 40 .x14 (x+y)) ∧
      Kept c (write c s 40 .x14 (x+y)) := by
  let q := phase c s 40
  have rx : (rX_bits (.Regidx 14)).run q = .ok x q := by
    have got : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x14 _ got]
  have ry : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans hy
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  refine quiet (i := 38) (j := 11) (fall := 40) (r := .x14) (op := .C_ADD (.Regidx 14,.Regidx 5))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_RTYPE (.Regidx 5) (.Regidx 14) (.Regidx 14) .ADD).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rx,ry]
  all_goals rfl

theorem at40 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 40))
    {x : Address} (hx : s.regs.get? .x13 = some x) :
    Route c s [ev c.g.d.a 40] (write c s 44 .x15 (x &&& 63#64)) ∧
      Kept c (write c s 44 .x15 (x &&& 63#64)) := by
  let q := phase c s 44
  have rx : (rX_bits (.Regidx 13)).run q = .ok x q := by
    have got : q.regs.get? .x13 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x13 _ got]
  refine quiet (i := 40) (j := 12) (fall := 44) (r := .x15) (op := .ITYPE (63,.Regidx 13,.Regidx 15,.ANDI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_ITYPE 63 (.Regidx 13) (.Regidx 15) .ANDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

theorem at44 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 44))
    {x : Address} (hx : s.regs.get? .x5 = some x) :
    Route c s [ev c.g.d.a 44] (write c s 46 .x5 (x+1)) ∧
      Kept c (write c s 46 .x5 (x+1)) := by
  let q := phase c s 46
  have rx : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  refine quiet (i := 44) (j := 13) (fall := 46) (r := .x5) (op := .C_ADDI (1,.Regidx 5))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_ITYPE 1 (.Regidx 5) (.Regidx 5) .ADDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl
private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


theorem lead (h : Ready c s vs (k+1) i) (fits : i+width c i ≤ c.g.d.a.stop) :
    ∃ t, Route c s ((blocks c.g.d.a).lead i) t ∧ Copying c t vs k i 0 := by
  obtain ⟨q,path,g,pc⟩ := enough h fits
  have pos : 1 ≤ width c i := (size _ _ _).1
  have low := h.low
  have sum : num i + num (width c i) = num (i+width c i) := (BitVec.ofNat_add _ _).symm
  have mask : (inputByte c i).zeroExtend 64 &&& 63#64 = acc c i 0 := firstMask _
  have next : num i + 1 = num (i+1) := by simp [num,BitVec.ofNat_add]
  let u := write c q 40 .x14 (num (i+width c i))
  let v := write c u 44 .x15 (acc c i 0)
  let t := write c v 46 .x5 (num (i+1))
  have one : Route c q [ev c.g.d.a 38] u ∧ Kept c u := by
    have z := at38 g.kept pc g.span g.pos
    rw [BitVec.add_comm,sum] at z
    exact z
  have two : Route c u [ev c.g.d.a 40] v ∧ Kept c v := by
    have byte : u.regs.get? .x13 = some ((inputByte c i).zeroExtend 64) := by
      simp (disch := decide) only [u,write,phase,setReg,read_put_other,g.first]
    have z := at40 one.2 (read_put _ _ _) byte
    rw [mask] at z
    exact z
  have three : Route c v [ev c.g.d.a 44] t ∧ Kept c t := by
    have cursor : v.regs.get? .x5 = some (num i) := by
      simp (disch := decide) only [v,u,write,phase,setReg,read_put_other,g.pos]
    have z := at44 two.2 (read_put _ _ _) cursor
    rw [next] at z
    exact z
  refine ⟨t,((path.append one.1).append two.1).append three.1,
    ⟨⟨⟨three.2,g.written⟩,h.len,by omega,by omega,?_,?_,?_,?_,?_⟩,read_put _ _ _,h.low,fits,?_,?_⟩⟩
  all_goals simp (disch := decide) only [t,v,u,write,phase,setReg,read_put_other,read_put,
    g.packet,g.stop,g.output,g.left]

end Quic.V3.RVBody
