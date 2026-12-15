import Proofs.QuicCheckEventRISCV64Jump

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
open Quic.CloseTimer.RISCV64 (add_immediate)

theorem exitbad (h : At c (.last .bad) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .bad) t ∧ Finished model c t 0 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 214) := h.pc
  let q := write c s 216 .x5 0
  have first : Route c s [ev c.g.d.a 214] q ∧ Kept c q := by
    refine quiet (i := 214) (j := 65) (fall := 216) (r := .x5) (op := .C_LI (0,.Regidx 5))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 0 (.Regidx 0) (.Regidx 5) 0 rfl rfl
  have live : Live c q := h.toLive.writeReg 216 .x5 0 (by simp [scratch]) (by decide)
  obtain ⟨t,last,out⟩ := store (v := 0) live (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  exact ⟨_,first.1.append last,out⟩

theorem exitgood (h : At c (.last .good) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .good) t ∧ Finished model c t 1 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 210) := h.pc
  let q := write c s 212 .x5 1
  have first : Route c s [ev c.g.d.a 210] q ∧ Kept c q := by
    refine quiet (i := 210) (j := 63) (fall := 212) (r := .x5) (op := .C_LI (1,.Regidx 5))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 1 (.Regidx 0) (.Regidx 5) 0 rfl rfl
  have live : Live c q := h.toLive.writeReg 212 .x5 1 (by simp [scratch]) (by decide)
  have jump := go212 live.kept (read_put _ _ _)
  have ready := live.jumpedAt 214 216 true
  obtain ⟨t,last,out⟩ := store (v := 1) ready (read_put _ _ _) (by
    simp (disch := decide) only [jumped,q,write,phase,setReg,if_true,read_put_other,read_put])
  exact ⟨_,first.1.append (jump.append last),out⟩

theorem exitunknown (h : At c (.last .unknown) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .unknown) t ∧ Finished model c t 0 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 80) := h.pc
  have jump := go80 h.kept pc
  have atNext : At c (.last .bad) (jumped c s 82 214 true) := by
    exact ⟨h.toLive.jumpedAt 82 214 true,read_put _ _ _,True.intro⟩
  obtain ⟨t,last,out⟩ := exitbad atNext
  exact ⟨_,jump.append last,out⟩

theorem exitopened (h : At c (.last .opened) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .opened) t ∧ Finished model c t 1 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 158) := h.pc
  have jump := go158 h.kept pc
  have atNext : At c (.last .good) (jumped c s 160 210 true) := by
    exact ⟨h.toLive.jumpedAt 160 210 true,read_put _ _ _,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitwritten (h : At c (.last .written) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .written) t ∧ Finished model c t 1 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 180) := h.pc
  have jump := go180 h.kept pc
  have atNext : At c (.last .good) (jumped c s 182 210 true) := by
    exact ⟨h.toLive.jumpedAt 182 210 true,read_put _ _ _,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitclosed (h : At c (.last .closed) s) :
    ∃ t, Route c s ((blocks c.g.d.a).last .closed) t ∧ Finished model c t 1 := by
  have pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 188) := h.pc
  have jump := go188 h.kept pc
  have atNext : At c (.last .good) (jumped c s 190 210 true) := by
    exact ⟨h.toLive.jumpedAt 190 210 true,read_put _ _ _,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

end Quic.CheckEvent.RVBody
