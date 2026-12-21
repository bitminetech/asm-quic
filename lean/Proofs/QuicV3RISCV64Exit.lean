import Proofs.QuicV3RISCV64Compare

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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem linkAligned (c : Call) : Sail.BitVec.access c.g.d.a.ret 0 = 0#1 := by
  rw [c.g.d.resume,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have h := c.g.d.site
  simp only [Linked.sites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem Live.phasePC (h : Live c s vs) (off : Nat) :
    Live c (setReg (phase c s off) .PC (atByte c.g.d.a.entry off)) vs :=
  ⟨(h.kept.phaseAt off).set .PC _ (by simp [scratch]),h.written⟩

theorem Live.taken (h : Live c s vs) (off target : Nat) :
    Live c (setReg (phase c (phase c s off) target) .PC (atByte c.g.d.a.entry target)) vs :=
  ⟨((h.kept.phaseAt off).phaseAt target).set .PC _ (by simp [scratch]),h.written⟩

/-- The same machine and first-return rule, with an extra register-presence
    conclusion needed when a decoder returns to another verified function. -/
def withRegisters : Model .linuxRV :=
  { model with abi := fun c t => ABI c t ∧ RetainsRegs c.g.s t }

theorem success (h : Live c s vs) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 82)) :
    ∃ t, Route c s [ev c.g.d.a 82,ev c.g.d.a 84] t ∧
      ReturnedWith withRegisters c t 0 ∧ Published c.g.d.a (wordsAt c t) vs := by
  let u := write c s 84 .x10 0
  have one : Route c s [ev c.g.d.a 82] u ∧ Kept c u := by
    refine quiet (i := 82) (j := 26) (fall := 84) (r := .x10) (op := .C_LI (0,.Regidx 10))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 0 (.Regidx 0) (.Regidx 10) 0 (by rfl) (by rfl)
  let q := phase c u 86
  have good := one.2.phaseAt 86
  let t := setReg (setReg q .nextPC c.g.d.a.ret) .PC c.g.d.a.ret
  have link : q.regs.get? .x1 = some c.g.d.a.ret :=
    (good.regs _ (by simp [scratch])).trans c.grants.link
  have two : Route c u [ev c.g.d.a 84] t := by
    refine tick (i := 84) (t := setReg q .nextPC c.g.d.a.ret) 27
      (by decide) rfl (by decide) (read_put _ _ _) one.2.st
      86 (by decide +kernel) _ rfl (by intro a n bad;cases bad) (by intro a n bad;cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    exact run_link_return q _ (atByte c.g.d.a.entry 86) link (read_put _ _ _) (linkAligned c) zca lpad
  have final : Kept c t :=
    (good.set .nextPC _ (by simp [scratch])).set .PC _ (by simp [scratch])
  refine ⟨t,one.1.append two,⟨⟨⟨read_put _ _ _,final.resident,final.regs⟩,final.present⟩,final.outside,read_put _ _ _,?_⟩,h.written⟩
  change t.regs.get? .x10 = some 0
  simp (disch := decide) only [t,q,u,write,phase,setReg,read_put_other,read_put]

theorem reject (h : Live c s vs) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 86)) :
    ∃ t, Route c s [ev c.g.d.a 86,ev c.g.d.a 88] t ∧
      ReturnedWith withRegisters c t 2 ∧ Published c.g.d.a (wordsAt c t) vs := by
  let u := write c s 88 .x10 2
  have one : Route c s [ev c.g.d.a 86] u ∧ Kept c u := by
    refine quiet (i := 86) (j := 28) (fall := 88) (r := .x10) (op := .C_LI (2,.Regidx 10))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 2 (.Regidx 0) (.Regidx 10) 0 (by rfl) (by rfl)
  let q := phase c u 90
  have good := one.2.phaseAt 90
  let t := setReg (setReg q .nextPC c.g.d.a.ret) .PC c.g.d.a.ret
  have link : q.regs.get? .x1 = some c.g.d.a.ret :=
    (good.regs _ (by simp [scratch])).trans c.grants.link
  have two : Route c u [ev c.g.d.a 88] t := by
    refine tick (i := 88) (t := setReg q .nextPC c.g.d.a.ret) 29
      (by decide) rfl (by decide) (read_put _ _ _) one.2.st
      90 (by decide +kernel) _ rfl (by intro a n bad;cases bad) (by intro a n bad;cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    exact run_link_return q _ (atByte c.g.d.a.entry 90) link (read_put _ _ _) (linkAligned c) zca lpad
  have final : Kept c t :=
    (good.set .nextPC _ (by simp [scratch])).set .PC _ (by simp [scratch])
  refine ⟨t,one.1.append two,⟨⟨⟨read_put _ _ _,final.resident,final.regs⟩,final.present⟩,final.outside,read_put _ _ _,?_⟩,h.written⟩
  change t.regs.get? .x10 = some 2
  simp (disch := decide) only [t,q,u,write,phase,setReg,read_put_other,read_put]

end Quic.V3.RVBody
