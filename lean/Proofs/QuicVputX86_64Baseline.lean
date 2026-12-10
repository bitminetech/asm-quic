import Expected.QuicVputX86_64Baseline
import Proofs.QuicVputX86_64
import Proofs.QuicPut24Contract

namespace Quic.Vput.X86_64

open Quic.Put24.Contract Registered X86

private theorem bound : Bound := by
  intro s
  rcases widths (value s) with h | h | h | h <;>
    cases k : fits (value s) (available s) <;> simp [fuel, h, k]

private theorem publicDuration : PublicDuration := by
  intro b d s u es eu pub Environment env retireCost eventCost
  have traceEq := equal.publicControlAndAddresses b d s u es eu pub
  obtain ⟨_, _, _, _, _, _, width, amount⟩ := pub
  have stepCount : fuel s = fuel u := by simp [fuel, width, amount, fits]
  rw [traceEq, stepCount]

private theorem capacityStatus (os : OS) : Executions os fun _ s t _ =>
    t.regs.rax = Registered.status (value s) (available s) := by
  intro load s t trace entry ran
  have href := equal.referenceOutput load.actualEntry s entry.core t trace ran
  rw [result_cases] at href
  by_cases h : Enough (value s) (available s)
  · simp [fits, h, Registered.status] at href ⊢
    exact href.1
  · simp [fits, h, Registered.status] at href ⊢
    exact href.1

private theorem rollback (os : OS) : Executions os fun _ s t _ =>
    ¬ Enough (value s) (available s) → t.mem = s.mem := by
  intro load s t trace entry ran short
  have href := equal.referenceOutput load.actualEntry s entry.core t trace ran
  rw [result_cases] at href
  simp [fits, short] at href
  exact href.2

set_option maxHeartbeats 8000000 in
private theorem footprint (os : OS) : Executions os fun load s _ trace =>
    ObservationsAllowed load.actualEntry s trace := by
  intro load s t trace entry ran
  obtain ⟨u, run, _⟩ := expectedRun load.actualEntry s entry.core
  rw [run] at ran
  cases ran
  
  cases h : fits (value s) (available s)
  all_goals
    have enabled : (fits (value s) (available s) = true) ↔ Enough (value s) (available s) := by simp [fits]
    simp only [tailTrace, Bool.false_eq_true, if_true, if_false]
    simp only [ObservationsAllowed, ← enabled, h,
      Bool.false_eq_true, true_and, false_and]
    rcases widths (value s) with w | w | w | w <;>
    simp only [prefixTrace, successTrace, byteTrace, addr, w,
      if_true, if_false, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.forall_mem_cons,
       Nat.reduceEqDiff] <;>
    repeat' apply And.intro
  all_goals first
    | rfl
    | exact True.intro
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, Or.inl rfl⟩
    | exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    | exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    | exact Or.inl ⟨rfl, rfl⟩
    | (apply Or.inr; refine ⟨_, ?_, rfl, rfl⟩; decide)
    | (refine ⟨_, ?_, rfl⟩; decide)
    | (refine ⟨0, by decide, ?_⟩; simp)
    | (intro _ impossible; simp at impossible)

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  refine { equal with
    referenceStatus := capacityStatus os
    sufficientCapacity := ?_
    rollback := rollback os
    commitPropagation := rollback os
    memoryBounds := ⟨equal.memoryBounds, footprint os ⟩
    callingConvention := ⟨direct_target_after_slide _, equal.callingConvention, ?_⟩
    terminationAndBounds := ⟨equal.terminationAndBounds, bound⟩
    timingModel := publicDuration
    otherTimingClaims := publicDuration }
  · intro load s t trace entry ran
    rw [capacityStatus os load s t trace entry ran]
    by_cases h : Enough (value s) (available s) <;> simp [Registered.status, h]
  · intro load s t trace entry ran
    have pc := (equal.callingConvention load.actualEntry s entry.core t trace ran).1
    rw [entry.returnAddress] at pc
    exact pc

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vput.X86_64
