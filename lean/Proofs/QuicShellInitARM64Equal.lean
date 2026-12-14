import Proofs.QuicShellInitARM64Return
import Expected.QuicShellInitARM64Baseline
import Proofs.QuicShellInitContract

namespace Quic.ShellInit.ARM64

open Quic.ShellSockaddr (Address TraceEvent OS)
open Arm64 hiding TraceEvent

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem deterministic {prog} {target : Address} {s t u : State} {es fs}
    (left : Fetched prog s es t) (right : Fetched prog s fs u)
    (lp : t.pc = target) (rp : u.pc = target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (ri _ List.mem_cons_self lp)
  | next _ f _ ih =>
    cases right with
    | done => exact False.elim (li _ List.mem_cons_self rp)
    | next _ g tail =>
      cases f.symm.trans g
      obtain ⟨eq,h⟩ := ih tail lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩

private theorem planSafe (os : OS) (short : Bool) :
    PlanSafe (profile os) short (serialized os).length (plan short) := by
  cases os <;> cases short <;> unfold PlanSafe <;> decide +kernel

private theorem concrete (os : OS) (l : Load (profile os)) (s : Invocation) :
    (registered os).Trace (key os l s) =
      trace l.actualEntry s.cpu (decide (s.extent < required)) := by
  change (plan (decide (s.extent < required))).map (Site.event (profile os) (key os l s)) = _
  cases os <;> cases h : decide (s.extent < required) <;>
    rfl

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Model.sound
  · intro l s h
    refine ⟨h.placement, ?_⟩
    cases os <;> exact ⟨h.entry.geometry, h.entry.space⟩
  · exact planSafe os
  · intro l s h
    obtain ⟨t, run, status, written, preserved, normal⟩ := verified h.entry
    refine ⟨t, ?_, congrArg some normal.1, congrArg some status, written, ?_, normal⟩
    · change (registered os).fetched l s ((registered os).Trace (key os l s)) t
      rw [concrete]
      exact run
    · cases os <;> exact preserved
  · intro l s es fs t u left right
    exact deterministic left.1 right.1 (Option.some.inj left.2.1) (Option.some.inj right.2.1)
      left.2.2 right.2.2

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

#print axioms linux_equal
end Quic.ShellInit.ARM64
