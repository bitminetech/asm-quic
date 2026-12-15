import Proofs.QuicStreamCloseRISCV64Mark

noncomputable section
namespace Quic.StreamClose.RVBody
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

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def conditional := if c.g.d.d.v.answer = 0 then [] else [24,26,28,30,34].map (ev c.g.d)

structure Returning (s : RAMMachine) : Prop where
  kept : Kept c s
  pc : s.regs.get? .PC = some (atByte c.g.d.entry 36)
  ptr : s.regs.get? .x2 = some c.g.d.base
  status : s.regs.get? .x10 = some 0
  link : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = c.g.d.ret
  output : Exact c.g.d (fun a => s.mem[(c.g.physical a).toNat]?)

theorem view (c : Call) (eq : s.mem = t.mem) (v : Address) :
    mappedBytes (mapping c.g s) v 8 = mappedBytes (mapping c.g t) v 8 := by
  apply viewEq
  intro i hi
  simp only [mapping,resident,Lookup.RVBody.mapping,mappedRead,eq]

theorem stillSaved (s : RAMMachine) (yes : c.g.d.d.v.answer ≠ 0) :
    mappedBytes (mapping c.g (writeFlag c s)) (c.g.d.base+24) 8 =
      mappedBytes (mapping c.g s) (c.g.d.base+24) 8 := by
  refine mappedOther c (phase c s 36) c.g.d.flagAddr (c.g.d.base+24)
    (mark (c.g.d.flags c.g.d.d.v.answer)) (flagWrite c yes) ?_
  intro i hi j hj eq
  have inside := (flagsFit c.g.d yes).1.sub (member (r := c.g.d.changed) (i := i)
    (flagsFit c.g.d yes).1.1 hi)
  apply c.grants.loans.cleanRAM inside
  change c.g.d.frame.Contains (atByte c.g.d.flagAddr i)
  rw [eq]
  exact c.grants.loans.localByte (i := 24) (j := j) (by change 24 + j < 32;omega)

theorem output (s : RAMMachine) :
    Exact c.g.d (fun a => (writeFlag c s).mem[(c.g.physical a).toNat]?) := by
  apply exactResult
  intro yes i hi
  rw [c.grants.writeLinear _ (flagWrite c yes) i hi]
  exact patchWord_byte (phase c s 36) (c.g.physical c.g.d.flagAddr)
    (mark (c.g.d.flags c.g.d.d.v.answer)) i hi

theorem returning (h : Back c t es) :
    ∃ u, Route c t (testTrace c ++ conditional c) u ∧ Returning c u := by
  obtain ⟨s,p⟩ := testRun c h
  have link := (view c p.mem _).trans (savedLink c h)
  by_cases z : c.g.d.d.v.answer = 0
  · refine ⟨s,?_,p.kept,?_,p.ptr,p.status,link,?_⟩
    · rw [conditional,if_pos z,List.append_nil];exact p.path
    · simpa only [branchSite,if_pos z] using p.pc
    · exact exactResult c.g.d _ (fun yes => False.elim (yes z))
  · have state := (view c p.mem _).trans (savedState c h)
    have pc : s.regs.get? .PC = some (atByte c.g.d.entry 24) := by
      simpa only [branchSite,if_neg z] using p.pc
    obtain ⟨a,k1⟩ := stateRegRun c p.kept pc p.ptr state
    have off : (stateReg c s).regs.get? .x11 = some c.g.d.d.v.answer := by
      simp (disch := decide) only [stateReg,write,phase,setReg,read_put_other,p.off]
    obtain ⟨b,k2⟩ := addressRun c k1 (read_put _ _ _)
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) off
    have v : mappedBytes (mapping c.g (addressReg c (stateReg c s))) c.g.d.flagAddr 8 =
        c.g.d.flags c.g.d.d.v.answer := (view c (s := s) p.mem _).trans (flagValue c h z)
    obtain ⟨d,k3⟩ := flagRun c k2 (read_put _ _ _)
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) v z
    obtain ⟨e,k4⟩ := markRun c k3 (read_put _ _ _)
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    let u := markReg c (flagReg c (addressReg c (stateReg c s)))
    have addr : u.regs.get? .x12 = some (c.g.d.d.b.state+c.g.d.d.v.answer) := by
      simp (disch := decide) only [u,markReg,flagReg,addressReg,write,phase,setReg,read_put_other,read_put]
    obtain ⟨f,k5⟩ := storeRun c k4 (read_put _ _ _) addr
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) z
    refine ⟨writeFlag c u,?_,k5,read_put _ _ _,?_,?_,(stillSaved c u z).trans link,output c u⟩
    · rw [conditional,if_neg z]
      exact .append p.path (.cons a (.cons b (.cons d (.cons e f))))
    all_goals
      simp (disch := decide) only [writeFlag,u,markReg,flagReg,addressReg,stateReg,write,
        phase,setReg,wordRegs,read_put_other,p.ptr,p.status]

end Quic.StreamClose.RVBody
