import Proofs.QuicCheckEventRISCV64Store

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
open Sail.ConcurrencyInterfaceV1.PreSail

theorem go80 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 80)) :
    Route c s [ev c.g.d.a 80] (setReg (phase c (phase c s 82) 214) .PC (atByte c.g.d.a.entry 214)) := by
  let q := phase c s 82
  have good := h.phaseAt 82
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 80) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 82) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 80 + sign_extend (m := 64) (134 : BitVec 21) =
      atByte c.g.d.a.entry 214 := by
    change c.g.d.a.entry + 80#64 + 134#64 = c.g.d.a.entry + 214#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 80) (t := phase c q 214) 25 (by decide) rfl (by decide) pc h.st 82
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 134 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go212 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 212)) :
    Route c s [ev c.g.d.a 212] (setReg (phase c (phase c s 214) 216) .PC (atByte c.g.d.a.entry 216)) := by
  let q := phase c s 214
  have good := h.phaseAt 214
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 212) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 214) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 212 + sign_extend (m := 64) (4 : BitVec 21) =
      atByte c.g.d.a.entry 216 := by
    change c.g.d.a.entry + 212#64 + 4#64 = c.g.d.a.entry + 216#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 216) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 212) (t := phase c q 216) 64 (by decide) rfl (by decide) pc h.st 214
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 4 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go158 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 158)) :
    Route c s [ev c.g.d.a 158] (setReg (phase c (phase c s 160) 210) .PC (atByte c.g.d.a.entry 210)) := by
  let q := phase c s 160
  have good := h.phaseAt 160
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 158) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 160) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 158 + sign_extend (m := 64) (52 : BitVec 21) =
      atByte c.g.d.a.entry 210 := by
    change c.g.d.a.entry + 158#64 + 52#64 = c.g.d.a.entry + 210#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 210) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 158) (t := phase c q 210) 48 (by decide) rfl (by decide) pc h.st 160
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 52 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go180 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 180)) :
    Route c s [ev c.g.d.a 180] (setReg (phase c (phase c s 182) 210) .PC (atByte c.g.d.a.entry 210)) := by
  let q := phase c s 182
  have good := h.phaseAt 182
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 180) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 182) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 180 + sign_extend (m := 64) (30 : BitVec 21) =
      atByte c.g.d.a.entry 210 := by
    change c.g.d.a.entry + 180#64 + 30#64 = c.g.d.a.entry + 210#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 210) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 180) (t := phase c q 210) 54 (by decide) rfl (by decide) pc h.st 182
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 30 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go188 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 188)) :
    Route c s [ev c.g.d.a 188] (setReg (phase c (phase c s 190) 210) .PC (atByte c.g.d.a.entry 210)) := by
  let q := phase c s 190
  have good := h.phaseAt 190
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 188) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 190) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 188 + sign_extend (m := 64) (22 : BitVec 21) =
      atByte c.g.d.a.entry 210 := by
    change c.g.d.a.entry + 188#64 + 22#64 = c.g.d.a.entry + 210#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 210) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 188) (t := phase c q 210) 57 (by decide) rfl (by decide) pc h.st 190
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 22 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go116 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 116)) :
    Route c s [ev c.g.d.a 116] (setReg (phase c (phase c s 118) 222) .PC (atByte c.g.d.a.entry 222)) := by
  let q := phase c s 118
  have good := h.phaseAt 118
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 116) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 118) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 116 + sign_extend (m := 64) (106 : BitVec 21) =
      atByte c.g.d.a.entry 222 := by
    change c.g.d.a.entry + 116#64 + 106#64 = c.g.d.a.entry + 222#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 222) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 116) (t := phase c q 222) 36 (by decide) rfl (by decide) pc h.st 118
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 106 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

theorem go148 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 148)) :
    Route c s [ev c.g.d.a 148] (setReg (phase c (phase c s 150) 222) .PC (atByte c.g.d.a.entry 222)) := by
  let q := phase c s 150
  have good := h.phaseAt 150
  have here : q.regs.get? .PC = some (atByte c.g.d.a.entry 148) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : (get_next_pc ()).run q = .ok (atByte c.g.d.a.entry 150) q := run_read _ .nextPC _ (read_put _ _ _)
  have dest : atByte c.g.d.a.entry 148 + sign_extend (m := 64) (74 : BitVec 21) =
      atByte c.g.d.a.entry 222 := by
    change c.g.d.a.entry + 148#64 + 74#64 = c.g.d.a.entry + 222#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 222) (alignedCode c (by decide))
    (c.grants.controls q good.st).2.2.2.2.1
  refine tick (i := 148) (t := phase c q 222) 45 (by decide) rfl (by decide) pc h.st 150
    (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
    ?_ (read_put _ _ _)
  change (execute_JAL 74 (.Regidx 0)).run q = _
  simp only [execute_JAL,run_bind,run_pure,ret,run_read _ .PC _ here,dest,permit]
  rfl

end Quic.CheckEvent.RVBody
