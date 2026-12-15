import Proofs.QuicV3RISCV64Inner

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

theorem at58 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 58))
    {x : Address} (hx : s.regs.get? .x15 = some x) :
    Route c s [ev c.g.d.a 58] (write c s 60 .x15 (x <<< (8 : Nat))) ∧
      Kept c (write c s 60 .x15 (x <<< (8 : Nat))) := by
  let q := phase c s 60
  have rx : (rX_bits (.Regidx 15)).run q = .ok x q := by
    have got : q.regs.get? .x15 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x15 _ got]
  refine quiet (i := 58) (j := 17) (fall := 60) (r := .x15) (op := .C_SLLI (8,.Regidx 15))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_SHIFTIOP 8 (.Regidx 15) (.Regidx 15) .SLLI).run q = _
  simp only [execute_SHIFTIOP,run_bind,run_pure,rx]
  all_goals rfl

theorem at60 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 60))
    {x : Address} (hx : s.regs.get? .x15 = some x)
    {y : Address} (hy : s.regs.get? .x17 = some y) :
    Route c s [ev c.g.d.a 60] (write c s 64 .x15 (x ||| y)) ∧
      Kept c (write c s 64 .x15 (x ||| y)) := by
  let q := phase c s 64
  have rx : (rX_bits (.Regidx 15)).run q = .ok x q := by
    have got : q.regs.get? .x15 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x15 _ got]
  have ry : (rX_bits (.Regidx 17)).run q = .ok y q := by
    have got : q.regs.get? .x17 = some y := (read_put_other _ _ _ _ (by decide)).trans hy
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x17 _ got]
  refine quiet (i := 60) (j := 18) (fall := 64) (r := .x15) (op := .RTYPE (.Regidx 17,.Regidx 15,.Regidx 15,.OR))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_RTYPE (.Regidx 17) (.Regidx 15) (.Regidx 15) .OR).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rx,ry]
  all_goals rfl

theorem at64 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 64))
    {x : Address} (hx : s.regs.get? .x5 = some x) :
    Route c s [ev c.g.d.a 64] (write c s 66 .x5 (x+1)) ∧
      Kept c (write c s 66 .x5 (x+1)) := by
  let q := phase c s 66
  have rx : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  refine quiet (i := 64) (j := 19) (fall := 66) (r := .x5) (op := .C_ADDI (1,.Regidx 5))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_ITYPE 1 (.Regidx 5) (.Regidx 5) .ADDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

open Sail.ConcurrencyInterfaceV1.PreSail

theorem jumpBack (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 66)) :
    Route c s [ev c.g.d.a 66] (setReg (phase c (phase c s 68) 46) .PC (atByte c.g.d.a.entry 46)) := by
  let q := phase c s 68
  have good := h.phaseAt 68
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 66) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 68) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 66 + sign_extend (m := 64) (-20 : BitVec 21) =
      atByte c.g.d.a.entry 46 := by
    change c.g.d.a.entry + 66#64 + (-20#64) = c.g.d.a.entry + 46#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 46) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 66) (t := phase c q 46) 20 (by decide) rfl (by decide) pc h.st 68
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL (-20) (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem more (h : Copying c s vs k i j) (lt : j+1 < width c i) :
    ∃ t, Route c s ((blocks c.g.d.a).more (i+(j+1))) t ∧ Copying c t vs k i (j+1) := by
  obtain ⟨q,path,g,pc⟩ := again h lt
  have fits := h.fits
  have low := h.beginAt
  have bound : i+(j+1) < c.g.d.a.stop := by omega
  let b := inputByte c (i+(j+1))
  obtain ⟨one,gu,pu⟩ := tailByte g.toLoop pc bound
  let u := byteState c q (i+(j+1)) 54 .x17 (b.zeroExtend 64)
  let v := write c u 60 .x15 (acc c i j <<< (8 : Nat))
  let w := write c v 64 .x15 (acc c i (j+1))
  let z := write c w 66 .x5 (num (i+(j+1+1)))
  let t := setReg (phase c (phase c z 68) 46) .PC (atByte c.g.d.a.entry 46)
  have prior : u.regs.get? .x15 = some (acc c i j) := by
    simp (disch := decide) only [u,byteState,write,phase,setReg,read_put_other,g.payload]
  have two := at58 gu.kept pu prior
  have three : Route c v [ev c.g.d.a 60] w ∧ Kept c w := by
    have x : v.regs.get? .x15 = some (acc c i j <<< (8 : Nat)) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have y : v.regs.get? .x17 = some ((inputByte c (i+(j+1))).zeroExtend 64) := by
      simp (disch := decide) only [v,u,b,byteState,write,phase,setReg,read_put_other,read_put]
    have e := at60 two.2 (read_put _ _ _) x y
    rw [nextAcc] at e
    exact e
  have four : Route c w [ev c.g.d.a 64] z ∧ Kept c z := by
    have cursor : w.regs.get? .x5 = some (num (i+(j+1))) := by
      simp (disch := decide) only [w,v,u,byteState,write,phase,setReg,read_put_other,g.pos]
    have e := at64 three.2 (read_put _ _ _) cursor
    rw [nextPos] at e
    exact e
  have five := jumpBack four.2 (read_put _ _ _)
  have live : Live c z vs := ⟨four.2,g.written⟩
  refine ⟨t,((((path.append one).append two.1).append three.1).append four.1).append five,
    ⟨⟨live.taken 68 46,h.len,by omega,by omega,?_,?_,?_,?_,?_⟩,read_put _ _ _,low,fits,?_,?_⟩⟩
  all_goals simp (disch := decide) only [t,z,w,v,u,byteState,write,phase,setReg,read_put_other,
    read_put,g.packet,g.stop,g.output,g.left,g.endAt]

end Quic.V3.RVBody
