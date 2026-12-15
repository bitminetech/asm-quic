import Proofs.QuicOnCloseRISCV64Forward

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

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
theorem view (c : Call) (eq : s.mem = t.mem) (v : Address) :
    mappedBytes (mapping c.g s) v 8 = mappedBytes (mapping c.g t) v 8 := by
  apply viewEq
  intro i hi
  simp only [mapping,resident,Lookup.RVBody.mapping,mappedRead,eq]

theorem stillSaved (s : RAMMachine) (yes : c.g.d.d.v.answer ≠ 0) :
    mappedBytes (mapping c.g (writeFlag c s)) (c.g.d.base+16) 8 =
      mappedBytes (mapping c.g s) (c.g.d.base+16) 8 := by
  refine mappedOther c (phase c s 54) c.g.d.flagAddr (c.g.d.base+16)
    (mark (c.g.d.flags c.g.d.d.v.answer)) (flagWrite c yes) ?_
  intro i hi j hj eq
  have inside := (flagsFit c.g.d yes).1.sub (member (r := c.g.d.changed) (i := i)
    (flagsFit c.g.d yes).1.1 hi)
  apply c.grants.loans.cleanRAM inside
  change c.g.d.frame.Contains (atByte c.g.d.flagAddr i)
  rw [eq]
  exact c.grants.loans.localByte (i := 16) (j := j) (by change 16 + j < 32;omega)

def gateTrace := [26,28,32,36,38].map (ev c.g.d)
structure Gated (t u : RAMMachine) : Prop where
  route : Route c t (testTrace c ++ gateTrace c) u
  kept : Kept c u
  pc : u.regs.get? .PC = some (atByte c.g.d.entry (gateSite c))
  conn : u.regs.get? .x7 = some c.g.d.conn
  state : u.regs.get? .x12 = some c.g.d.d.b.state
  ptr : u.regs.get? .x2 = some c.g.d.base
  status : u.regs.get? .x10 = some 0
  mem : u.mem = t.mem

theorem gatedRun (h : Back c t es) (z : c.g.d.d.v.answer ≠ 0) :
    ∃ u, Gated c t u := by
  obtain ⟨s,p⟩ := testRun c h
  have state := (view c p.mem _).trans (savedState c h)
  have pc : s.regs.get? .PC = some (atByte c.g.d.entry 26) := by
    simpa only [branchSite,if_neg z] using p.pc
  obtain ⟨a,k1⟩ := stateRegRun c p.kept pc p.ptr state
  have off : (stateReg c s).regs.get? .x11 = some c.g.d.d.v.answer := by
    simp (disch := decide) only [stateReg,write,phase,setReg,read_put_other,p.off]
  obtain ⟨b,k2⟩ := addressRun c k1 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) off
  have v : mappedBytes (mapping c.g (addressReg c (stateReg c s))) (c.g.d.conn+8) 8 =
      c.g.d.selected.state := (view c (s := s) p.mem _).trans (stateValue c h z)
  obtain ⟨d,k3⟩ := lifeRun c k2 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) v z
  obtain ⟨e,k4⟩ := gateRun c k3 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  let u := lifeReg c (addressReg c (stateReg c s))
  refine ⟨gated c u,.append p.path (.cons a (.cons b (.cons d e))),k4,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [gated,gateSite]
    split <;> simp (disch := decide) only [u,boundReg,lifeReg,addressReg,stateReg,write,
      phase,setReg,read_put_other,read_put,p.ptr,p.status,p.mem]
  all_goals exact p.mem

end Quic.OnClose.RVBody
