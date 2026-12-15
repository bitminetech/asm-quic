import Proofs.QuicCheckEventRISCV64Enter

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

structure Returning (c : Call) (v : Address) (s : RAMMachine) : Prop where
  kept : Kept c s
  sp : s.regs.get? .x2 = some (c.g.d.a.sp-16)
  lr : wordsAt c s (c.g.d.a.sp-8) = c.g.d.a.ret
  zero : s.regs.get? .x10 = some (0)
  value : wordsAt c s c.g.d.a.output = v

variable {v : Address}

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem linkAligned (c : Call) : Sail.BitVec.access c.g.d.a.ret 0 = 0#1 := by
  rw [c.g.d.resume,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have h := c.g.d.site
  simp only [Linked.sites,List.mem_cons,List.not_mem_nil,or_false] at h
  rw [h];decide +kernel

def restore (c : Call) (t : RAMMachine) := write c t 224 .x1 c.g.d.a.ret
def unwind (c : Call) (t : RAMMachine) := write c (restore c t) 226 .x2 c.g.d.a.sp
def finish (c : Call) (t : RAMMachine) :=
  setReg (setReg (phase c (unwind c t) 228) .nextPC c.g.d.a.ret) .PC c.g.d.a.ret

theorem restoreRun (h : Returning c v s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 222)) :
    Route c s [load c.g.d.a 222 (c.g.d.a.sp-8) 8] (restore c s) ∧ Kept c (restore c s) := by
  let z := phase c s 224
  have scope : CanRead .linuxRV c.g.d.a (base c+8) 8 := .inr ⟨8,by decide,by decide,rfl⟩
  have addr : base c+8 = c.g.d.a.sp-8 := by unfold base;bv_omega
  have rd : (rX_bits (.Regidx 2)).run z = .ok (base c) z := by
    have ptr : z.regs.get? .x2 = some (base c) := (read_put_other _ _ _ _ (by decide)).trans h.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have f := h.kept.phaseAt 224
  refine ⟨tick (i := 222) (t := setReg z .x1 c.g.d.a.ret) 68 (by decide) rfl (by decide) pc
    h.kept.st 224 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (f.set .x1 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · have sp : s.regs.get? .x2 = some (base c) := h.sp
    unfold observe load reg;rw [sp];simp [addr];exact addr
  · intro x w eq
    change some (c.g.d.a.sp-8,8) = some (x,w) at eq
    cases eq;rw [← addr];exact scope
  · exact loadWord c f.st 8 _ (.Regidx 1) _ rd scope (align c) (by
      have e : mappedBytes (mapping c.g z) (base c+8) 8 = c.g.d.a.ret := by
        rw [addr];exact h.lr
      erw [e];rfl)

theorem exitRun (h : Returning c v s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 222)) :
    ∃ t, Route c s [load c.g.d.a 222 (c.g.d.a.sp-8) 8,ev c.g.d.a 224,ev c.g.d.a 226] t ∧
      Finished model c t v := by
  obtain ⟨a,f⟩ := restoreRun h pc
  have inc : Route c (restore c s) [ev c.g.d.a 224] (unwind c s) ∧ Kept c (unwind c s) := by
    let q := phase c (restore c s) 226
    have rd : (rX_bits (.Regidx 2)).run q = .ok (base c) q := by
      have got : q.regs.get? .x2 = some (base c) := by
        simp (disch := decide) only [q,restore,write,phase,setReg,read_put_other,h.sp,base]
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
    refine quiet (i := 224) (j := 69) (fall := 226) (r := .x2) (op := .C_ADDI (16,.Regidx 2))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) f ?_
    exact add_immediate 16 (.Regidx 2) (.Regidx 2) _ rd (by
      have eq : base c + (16 : BitVec 12).signExtend 64 = c.g.d.a.sp := by
        change c.g.d.a.sp-16+16 = _;bv_omega
      rw [eq];rfl)
  let q := phase c (unwind c s) 228
  have good := inc.2.phaseAt 228
  have link : q.regs.get? .x1 = some c.g.d.a.ret := by
    simp (disch := decide) only [q,unwind,restore,write,phase,setReg,read_put_other,read_put]
  have last : Route c (unwind c s) [ev c.g.d.a 226] (finish c s) := by
    refine tick (i := 226) (t := setReg q .nextPC c.g.d.a.ret) 70
      (by decide) rfl (by decide) (read_put _ _ _) inc.2.st
      228 (by decide +kernel) _ rfl
      (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    exact run_link_return q _ (atByte c.g.d.a.entry 228) link (read_put _ _ _)
      (linkAligned c) zca lpad
  have kept : Kept c (finish c s) :=
    (good.set .nextPC _ (by simp [scratch])).set .PC _ (by simp [scratch])
  have sp : (finish c s).regs.get? .x2 = some c.g.d.a.sp := by
    simp (disch := decide) only [finish,unwind,write,phase,setReg,read_put_other,read_put]
  have zero : (finish c s).regs.get? .x10 = some 0 := by
    simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,h.zero]
  exact ⟨_,a.append (inc.1.append last),⟨read_put _ _ _,sp,kept.regs⟩,kept.outside,
    read_put _ _ _,zero,h.value⟩

end Quic.CheckEvent.RVBody
