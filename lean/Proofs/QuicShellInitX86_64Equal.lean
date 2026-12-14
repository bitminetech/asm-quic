import Proofs.QuicShellInitX86_64
import Expected.QuicShellInitX86_64Baseline
import Proofs.QuicShellInitContract

namespace Quic.ShellInit.X86_64

open Quic.ShellSockaddr (Address TraceEvent OS)
open X86

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem deterministic {os base} {target : Address} {s t u : Cpu} {es fs}
    (left : Fetched os base s es t) (right : Fetched os base s fs u)
    (lp : t.rip = target) (rp : u.rip = target)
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
    PlanSafe (profile os) short (bytes os).length (plan short) := by
  cases os <;> cases short <;> unfold PlanSafe <;> decide +kernel

private theorem concrete (os : OS) (l : Load (profile os)) (s : Invocation) :
    (registered os).Trace (key os l s) =
      trace l.actualEntry s.cpu (decide (s.extent < required)) := by
  change (plan (decide (s.extent < required))).map (Site.event (profile os) (key os l s)) = _
  cases os <;> cases h : decide (s.extent < required) <;>
    simp [plan, Site.event, key, frameBase, frameSize, profile, trace]

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Model.sound
  · intro l s h
    refine ⟨h.placement, ?_⟩
    cases os <;> simp only [Geometry,frameBase,profile,frameSize,registered,key,Profile.stack,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add, Nat.zero_le, and_true] <;> exact h.entry.geometry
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
end Quic.ShellInit.X86_64
