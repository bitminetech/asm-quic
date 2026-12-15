import Proofs.QuicStreamCloseRISCV64Return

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
theorem linkAligned : Sail.BitVec.access c.g.d.ret 0 = 0#1 := by
  rw [c.g.d.resume,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

def unwind (t : RAMMachine) := write c (restore c t) 40 .x2 (c.g.d.base+32)
def finish (t : RAMMachine) :=
  setReg (setReg (phase c (unwind c t) 42) .nextPC c.g.d.ret) .PC c.g.d.ret
def ending := [ev c.g.d 36,ev c.g.d 38,ev c.g.d 40]

theorem unwindRun (h : Returning c t) (good : Kept c (restore c t)) :
    Route c (restore c t) [ev c.g.d 38] (unwind c t) ∧ Kept c (unwind c t) := by
  let q := phase c (restore c t) 40
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have got : q.regs.get? .x2 = some c.g.d.base := by
      simp (disch := decide) only [q,restore,write,phase,setReg,read_put_other,h.ptr]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  exact quiet (j := 16) (r := .x2) (op := .C_ADDI16SP 2)
    (by decide) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by intro a b d;rfl)
    (by simp [scratch]) (read_put _ _ _) good (add_immediate 32 (.Regidx 2) (.Regidx 2) _ rd rfl)

theorem exitRun (h : Returning c t) :
    Route c t (ending c) (finish c t) ∧ ABI c (finish c t) := by
  obtain ⟨a,f⟩ := restoreRun c h.kept h.pc h.ptr h.link
  obtain ⟨b,g⟩ := unwindRun c h f
  let q := phase c (unwind c t) 42
  have good := g.phaseAt 42
  have link : q.regs.get? .x1 = some c.g.d.ret := by
    simp (disch := decide) only [q,unwind,restore,write,phase,setReg,read_put_other,read_put]
  have last : Route c (unwind c t) [ev c.g.d 40] (finish c t) := by
    refine tick (i := 40) (t := setReg q .nextPC c.g.d.ret) 17
      (by decide) (by rfl) (by decide) (read_put _ _ _) g.st
      42 (by decide +kernel) _ (by rfl)
      (by intro a n bad;cases bad) (by intro a n bad;cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    have effect := run_link_return q _ (atByte c.g.d.entry 42) link (read_put _ _ _)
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

def events (xs : List Obs) := ((beginning c ++ xs) ++ (testTrace c ++ conditional c)) ++ ending c

theorem traceEq (xs : List Obs) : events c xs = recorded model c.g.d xs := by
  change events c xs = trace c.g.d.entry c.g.d.base c.g.d.d.b.state c.g.d.d.v.answer xs
  simp only [events,beginning,testTrace,conditional,ending,trace,List.append_assoc,List.map_cons,
    List.map_nil,ev]

theorem bound (h : Back c t es) : (events c es).length ≤ limit .linuxRV := by
  have small : es.length ≤ Lookup.limit .linuxRV .stream := h.run.bound
  have n : (Linked.offsets .linuxRV).length = 18 := rfl
  simp only [limit,n,events,beginning,testTrace,conditional,ending,List.length_append,
    List.length_cons,List.length_nil,List.length_map]
  split <;> simp only [List.length_cons,List.length_nil,List.length_map] <;> omega

theorem total : Total model := by
  intro arg
  let c : Call := arg
  obtain ⟨t,xs,h⟩ := entered c
  obtain ⟨s,route,r⟩ := returning c h
  obtain ⟨path,abi⟩ := exitRun c r
  have whole : Route c c.g.s (events c xs) (finish c s) :=
    .append (.append (.append (setupRun c).1 h.path) route) path
  refine ⟨finish c s,events c xs,⟨whole.first,abi.1⟩,whole,⟨xs,h.nested,traceEq c xs⟩,
    bound c h,abi,r.kept.outside,?_,r.output⟩
  change (finish c s).regs.get? .x10 = some 0
  simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,r.status]

theorem equal : Quic.Baseline.Equal (requirements model) :=
  baseline _ (Lookup.RVBody.equal .stream) total

end Quic.StreamClose.RVBody
