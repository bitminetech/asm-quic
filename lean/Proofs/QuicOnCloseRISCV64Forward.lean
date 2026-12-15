import Proofs.QuicOnCloseRISCV64Args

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

open Quic.Lookup.RVBody (move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
theorem closeTargetEq : c.g.d.close.base = (Linked.transition .linuxRV).dest + 0 := by
  rw [closeTarget,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]

theorem closeDestination :
    atByte c.g.d.entry 70 + (-28918 : BitVec 21).signExtend 64 = c.g.d.close.base ∧
    c.g.d.close.returnPC = atByte c.g.d.entry 74 := by
  constructor
  · rw [closeTargetEq c,← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  · rw [ConnClose.Linked.Load.returnPC,closeCall];change c.g.d.entry + 70 + 4 = _;rw [BitVec.add_assoc];rfl

def forward (s : RAMMachine) :=
  setReg (setReg (setReg (phase c s 74)
    .nextPC c.g.d.close.base) .x1 (c.g.d.close.returnPC)) .PC c.g.d.close.base

theorem forwardRun (h : Kept c s) (pos : s.regs.get? .PC = some (atByte c.g.d.entry 70)) :
    Route c s [ev c.g.d 70] (forward c s) ∧ Kept c (forward c s) := by
  let q := phase c s 74
  have kept := h.phaseAt 74
  obtain ⟨dest,link⟩ := closeDestination c
  refine ⟨tick (i := 70) (t := setReg (setReg q .nextPC c.g.d.close.base) .x1
    (c.g.d.close.returnPC)) 26 (by decide) (by rfl)
    (by decide) pos h.st 74 (by decide +kernel)
    c.g.d.close.base (by rfl) (by intro a n bad;cases bad)
    (by intro a n bad;cases bad) ?_ ?_,?_⟩
  · have pc : q.regs.get? .PC = some (atByte c.g.d.entry 70) :=
      (read_put_other _ _ _ _ (by decide)).trans pos
    have effect := jump_link (-28918) _ (atByte c.g.d.entry 74) pc (read_put _ _ _)
      (by rw [dest,closeTargetEq c];decide +kernel) (c.grants.controls _ kept.st).2.2.2.2.1
    rw [dest,← link] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((kept.set .nextPC _ (by simp [scratch])).set .x1 _ (by simp)).set
      .PC _ (by simp [scratch]))

end Quic.OnClose.RVBody
