import Proofs.QuicCheckEventRISCV64Nested

noncomputable section
namespace Quic.CheckEvent.RVBody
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
theorem move_into {q t : RAMMachine} (src dst : regidx) (value : Address)
    (read : (rX_bits src).run q = .ok value q)
    (written : (wX_bits dst value).run q = .ok () t) :
    (execute_RTYPE src (.Regidx 0) dst .ADD).run q = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,read]
  erw [BitVec.zero_add,written]
  rfl


open Quic.CloseTimer.RISCV64 (add_immediate jump_link)

theorem setup24 (h : At c (.last .addr24) s) :
    ∃ z, Route c s [ev c.g.d.a 108,ev c.g.d.a 110,ev c.g.d.a 112] z ∧
      Passed c 24 112 z := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 108) := h.pc
  let q := write c s 110 .x10 (atByte c.g.d.a.event 24)
  let u := write c q 112 .x11 c.g.d.a.output
  let w := phase c u 116
  let z := setReg (setReg (setReg w .nextPC (c.g.d.a.entry-48)) .x1
    (atByte c.g.d.a.entry 112+4)) .PC (c.g.d.a.entry-48)
  have a : Route c s [ev c.g.d.a 108] q ∧ Kept c q := by
    have rd : (rX_bits (.Regidx 10)).run (phase c s 110) = .ok c.g.d.a.event (phase c s 110) := by
      have got : (phase c s 110).regs.get? .x10 = some c.g.d.a.event :=
        (read_put_other _ _ _ _ (by decide)).trans h.event
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
    refine quiet (i := 108) (j := 33) (fall := 110) (r := .x10)
      (op := .C_ADDI (24,.Regidx 10))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 24 (.Regidx 10) (.Regidx 10) _ rd rfl
  have b : Route c q [ev c.g.d.a 110] u ∧ Kept c u := by
    have rd : (rX_bits (.Regidx 12)).run (phase c q 112) = .ok c.g.d.a.output (phase c q 112) := by
      have got : (phase c q 112).regs.get? .x12 = some c.g.d.a.output := by
        simp (disch := decide) only [phase,q,write,setReg,read_put_other,h.output]
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
    refine quiet (i := 110) (j := 34) (fall := 112) (r := .x11)
      (op := .C_MV (.Regidx 11,.Regidx 12))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) a.2 ?_
    exact move_into (.Regidx 12) (.Regidx 11) _ rd rfl
  have good := b.2.phaseAt 116
  have call : Route c u [ev c.g.d.a 112] z := by
    refine tick (i := 112) (t := setReg (setReg w .nextPC (c.g.d.a.entry-48)) .x1
        (atByte c.g.d.a.entry 112+4)) 35
      (by decide) rfl (by decide) (read_put _ _ _) b.2.st
      116 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    have here : w.regs.get? .PC = some (atByte c.g.d.a.entry 112) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have dest : atByte c.g.d.a.entry 112 + (-160 : BitVec 21).signExtend 64 = c.g.d.a.entry-48 := by
      change c.g.d.a.entry + 112#64 + (-160#64) = _;bv_omega
    have even : Sail.BitVec.access (c.g.d.a.entry-48) 0 = 0#1 := by
      simpa [atByte] using nestedAligned c 0 (by decide)
    have effect := jump_link (-160) _ (atByte c.g.d.a.entry 116) here (read_put _ _ _)
      (by rw [dest];exact even) (c.grants.controls _ good.st).2.2.2.2.1
    have next : atByte c.g.d.a.entry 116 = atByte c.g.d.a.entry 112+4 := by
      simp [atByte,BitVec.add_assoc]
    rw [dest,next] at effect
    exact effect
  have f : Kept c z := ((good.set .nextPC _ (by simp [scratch])).set .x1 _
    (by simp [scratch])).set .PC _ (by simp [scratch])
  refine ⟨z,a.1.append (b.1.append call),f,?_,h.lr,read_put _ _ _,?_,?_,?_⟩
  all_goals simp (disch := decide) only [z,w,u,q,write,phase,setReg,read_put_other,read_put,h.sp]

theorem setup32 (h : At c (.last .addr32) s) :
    ∃ z, Route c s [ev c.g.d.a 138,ev c.g.d.a 142,ev c.g.d.a 144] z ∧
      Passed c 32 144 z := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 138) := h.pc
  let q := write c s 142 .x10 (atByte c.g.d.a.event 32)
  let u := write c q 144 .x11 c.g.d.a.output
  let w := phase c u 148
  let z := setReg (setReg (setReg w .nextPC (c.g.d.a.entry-48)) .x1
    (atByte c.g.d.a.entry 144+4)) .PC (c.g.d.a.entry-48)
  have a : Route c s [ev c.g.d.a 138] q ∧ Kept c q := by
    have rd : (rX_bits (.Regidx 10)).run (phase c s 142) = .ok c.g.d.a.event (phase c s 142) := by
      have got : (phase c s 142).regs.get? .x10 = some c.g.d.a.event :=
        (read_put_other _ _ _ _ (by decide)).trans h.event
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
    refine quiet (i := 138) (j := 42) (fall := 142) (r := .x10)
      (op := .ITYPE (32,.Regidx 10,.Regidx 10,.ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 32 (.Regidx 10) (.Regidx 10) _ rd rfl
  have b : Route c q [ev c.g.d.a 142] u ∧ Kept c u := by
    have rd : (rX_bits (.Regidx 12)).run (phase c q 144) = .ok c.g.d.a.output (phase c q 144) := by
      have got : (phase c q 144).regs.get? .x12 = some c.g.d.a.output := by
        simp (disch := decide) only [phase,q,write,setReg,read_put_other,h.output]
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
    refine quiet (i := 142) (j := 43) (fall := 144) (r := .x11)
      (op := .C_MV (.Regidx 11,.Regidx 12))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) a.2 ?_
    exact move_into (.Regidx 12) (.Regidx 11) _ rd rfl
  have good := b.2.phaseAt 148
  have call : Route c u [ev c.g.d.a 144] z := by
    refine tick (i := 144) (t := setReg (setReg w .nextPC (c.g.d.a.entry-48)) .x1
        (atByte c.g.d.a.entry 144+4)) 44
      (by decide) rfl (by decide) (read_put _ _ _) b.2.st
      148 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    have here : w.regs.get? .PC = some (atByte c.g.d.a.entry 144) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have dest : atByte c.g.d.a.entry 144 + (-192 : BitVec 21).signExtend 64 = c.g.d.a.entry-48 := by
      change c.g.d.a.entry + 144#64 + (-192#64) = _;bv_omega
    have even : Sail.BitVec.access (c.g.d.a.entry-48) 0 = 0#1 := by
      simpa [atByte] using nestedAligned c 0 (by decide)
    have effect := jump_link (-192) _ (atByte c.g.d.a.entry 148) here (read_put _ _ _)
      (by rw [dest];exact even) (c.grants.controls _ good.st).2.2.2.2.1
    have next : atByte c.g.d.a.entry 148 = atByte c.g.d.a.entry 144+4 := by
      simp [atByte,BitVec.add_assoc]
    rw [dest,next] at effect
    exact effect
  have f : Kept c z := ((good.set .nextPC _ (by simp [scratch])).set .x1 _
    (by simp [scratch])).set .PC _ (by simp [scratch])
  refine ⟨z,a.1.append (b.1.append call),f,?_,h.lr,read_put _ _ _,?_,?_,?_⟩
  all_goals simp (disch := decide) only [z,w,u,q,write,phase,setReg,read_put_other,read_put,h.sp]

end Quic.CheckEvent.RVBody
