import Proofs.QuicOnCloseRISCV64Exit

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
def bypassTrace := testTrace c ++ if c.g.d.d.v.answer = 0 then [] else gateTrace c

theorem bypass (h : Back c t es) (no : ¬ c.g.d.active) :
    ∃ u, Route c t (bypassTrace c) u ∧ Returning c u ∧ u.mem = t.mem := by
  by_cases z : c.g.d.d.v.answer = 0
  · obtain ⟨s,p⟩ := testRun c h
    refine ⟨s,?_,⟨p.kept,?_,p.ptr,p.status,(view c p.mem _).trans (savedLink c h)⟩,p.mem⟩
    · rw [bypassTrace,if_pos z,List.append_nil];exact p.path
    · simpa only [branchSite,if_pos z] using p.pc
  · obtain ⟨s,p⟩ := gatedRun c h z
    have bad : 3 ≤ c.g.d.selected.state.toNat := Nat.le_of_not_lt (fun v => no ⟨z,v⟩)
    refine ⟨s,?_,⟨p.kept,?_,p.ptr,p.status,(view c p.mem _).trans (savedLink c h)⟩,p.mem⟩
    · rw [bypassTrace,if_neg z];exact p.route
    · simpa only [gateSite,if_pos bad] using p.pc

end Quic.OnClose.RVBody
