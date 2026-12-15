import Proofs.QuicOnCloseRISCV64Route

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
structure Returning (s : RAMMachine) : Prop where
  kept : Kept c s
  pc : s.regs.get? .PC = some (atByte c.g.d.entry 74)
  ptr : s.regs.get? .x2 = some c.g.d.base
  status : s.regs.get? .x10 = some 0
  link : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = c.g.d.ret

theorem linkAligned : Sail.BitVec.access c.g.d.ret 0 = 0#1 := by
  rw [c.g.d.resume,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

def unwind (t : RAMMachine) := write c (restore c t) 78 .x2 (c.g.d.base+32)
def finish (t : RAMMachine) :=
  setReg (setReg (phase c (unwind c t) 80) .nextPC c.g.d.ret) .PC c.g.d.ret
def ending := [ev c.g.d 74,ev c.g.d 76,ev c.g.d 78]

theorem unwindRun (h : Returning c t) (good : Kept c (restore c t)) :
    Route c (restore c t) [ev c.g.d 76] (unwind c t) ∧ Kept c (unwind c t) := by
  let q := phase c (restore c t) 78
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have got : q.regs.get? .x2 = some c.g.d.base := by
      simp (disch := decide) only [q,restore,write,phase,setReg,read_put_other,h.ptr]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  exact quiet (j := 28) (r := .x2) (op := .C_ADDI16SP 2)
    (by decide) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by intro a b d;rfl)
    (by simp [scratch]) (read_put _ _ _) good (add_immediate 32 (.Regidx 2) (.Regidx 2) _ rd rfl)

theorem exitRun (h : Returning c t) :
    Route c t (ending c) (finish c t) ∧ ABI c (finish c t) := by
  obtain ⟨a,f⟩ := restoreRun c h.kept h.pc h.ptr h.link
  obtain ⟨b,g⟩ := unwindRun c h f
  let q := phase c (unwind c t) 80
  have good := g.phaseAt 80
  have link : q.regs.get? .x1 = some c.g.d.ret := by
    simp (disch := decide) only [q,unwind,restore,write,phase,setReg,read_put_other,read_put]
  have last : Route c (unwind c t) [ev c.g.d 78] (finish c t) := by
    refine tick (i := 78) (t := setReg q .nextPC c.g.d.ret) 29
      (by decide) (by rfl) (by decide) (read_put _ _ _) g.st
      80 (by decide +kernel) _ (by rfl)
      (by intro a n bad;cases bad) (by intro a n bad;cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    have effect := run_link_return q _ (atByte c.g.d.entry 80) link (read_put _ _ _)
      (linkAligned c) zca lpad
    exact effect
  refine ⟨.append (.append a b) last,read_put _ _ _,?_⟩
  intro r no
  by_cases ra : r = .x1
  · subst r
    simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,read_put,c.grants.link]
  by_cases sp : r = .x2
  · subst r
    simp (disch := decide) only [finish,unwind,write,phase,setReg,read_put_other,read_put,c.grants.sp]
  exact ((good.set .nextPC c.g.d.ret (by simp [scratch])).set .PC c.g.d.ret
    (by simp [scratch])).regs r no ra sp

end Quic.OnClose.RVBody
