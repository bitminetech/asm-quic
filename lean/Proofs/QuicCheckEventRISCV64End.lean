import Proofs.QuicCheckEventRISCV64Setup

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

theorem exitaddr24 (h : At c (.last .addr24) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .addr24) t ∧
      Finished model c t (CheckAddr.word (field c 24) (field c (24+8))) := by
  have fit : 64 ≤ c.g.d.a.count := h.fact
  obtain ⟨z,first,g⟩ := setup24 h
  have even : Sail.BitVec.access (atByte c.g.d.a.entry 112+4) 0 = 0#1 := by
    have sum : atByte c.g.d.a.entry 112+4 = atByte c.g.d.a.entry 116 := by simp [atByte,BitVec.add_assoc]
    rw [sum];exact alignedCode c (by decide)
  obtain ⟨u,child,ret,post⟩ := nestedRun (link24 c (by omega)) g even
  have here : u.regs.get? .PC = some (atByte c.g.d.a.entry 116) := by rw [ret];simp [atByte,BitVec.add_assoc]
  have jump := go116 post.kept here
  have ready : Returning c (CheckAddr.word (field c 24) (field c (24+8)))
      (jumped c u 118 222 true) := by
    refine ⟨((post.kept.phaseAt 118).phaseAt 222).set .PC _ (by simp [scratch]),?_,post.lr,?_,post.value⟩
    all_goals simp (disch := decide) only [jumped,if_true,phase,setReg,read_put_other,post.sp,post.zero]
  obtain ⟨t,last,out⟩ := exitRun ready (read_put _ _ _)
  exact ⟨_,(first.append child).append (jump.append last),out⟩

theorem exitaddr32 (h : At c (.last .addr32) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .addr32) t ∧
      Finished model c t (CheckAddr.word (field c 32) (field c (32+8))) := by
  have fit : 120 ≤ c.g.d.a.count := h.fact
  obtain ⟨z,first,g⟩ := setup32 h
  have even : Sail.BitVec.access (atByte c.g.d.a.entry 144+4) 0 = 0#1 := by
    have sum : atByte c.g.d.a.entry 144+4 = atByte c.g.d.a.entry 148 := by simp [atByte,BitVec.add_assoc]
    rw [sum];exact alignedCode c (by decide)
  obtain ⟨u,child,ret,post⟩ := nestedRun (link32 c (by omega)) g even
  have here : u.regs.get? .PC = some (atByte c.g.d.a.entry 148) := by rw [ret];simp [atByte,BitVec.add_assoc]
  have jump := go148 post.kept here
  have ready : Returning c (CheckAddr.word (field c 32) (field c (32+8)))
      (jumped c u 150 222 true) := by
    refine ⟨((post.kept.phaseAt 150).phaseAt 222).set .PC _ (by simp [scratch]),?_,post.lr,?_,post.value⟩
    all_goals simp (disch := decide) only [jumped,if_true,phase,setReg,read_put_other,post.sp,post.zero]
  obtain ⟨t,last,out⟩ := exitRun ready (read_put _ _ _)
  exact ⟨_,(first.append child).append (jump.append last),out⟩

theorem finishAll {e : Exit} (h : At c (.last e) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last e) t ∧ Finished model c t (e.value (fields model c)) := by
  cases e with
  | unknown => exact exitunknown h
  | addr24 => exact exitaddr24 h
  | addr32 => exact exitaddr32 h
  | opened => exact exitopened h
  | written => exact exitwritten h
  | closed => exact exitclosed h
  | good => exact exitgood h
  | bad => exact exitbad h

end Quic.CheckEvent.RVBody
