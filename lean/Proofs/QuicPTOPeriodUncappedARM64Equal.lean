import Expected.QuicPTOPeriodUncappedARM64Equal
import Proofs.QuicPTOPeriodUncappedLinked
import Proofs.QuicPTOPeriodUncappedARM64Invalid
import Proofs.QuicPTOPeriodUncappedARM64Success

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

private theorem referenceCases (s : State) :
    result (inputs s) = (2, none) ∨ ∃ w, result (inputs s) = (0, some w) := by
  rw [← checkedPeriod_eq]
  unfold checkedPeriod
  split
  · exact Or.inl rfl
  · dsimp only
    split <;> split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

theorem equal_platform :
    ∀ base s, Entry base s →
      ∃ t, Fetched (program base) s (fullTrace base s) t ∧ t.mem = referenceMemory s ∧
        PlatformReturn s t ∧ (fullTrace base s).length ≤ 29 := by
  intro base s e
  by_cases invalid : 2 < (inputs s).space.toNat
  · obtain ⟨t, fetched, mem, norm⟩ := invalidSpace base s e invalid
    refine ⟨t, ?_, mem, norm, ?_⟩
    · simpa only [fullTrace, if_pos invalid, invalidTrace, eventAt] using fetched
    · simp [fullTrace, invalid, invalidTrace]
  · rcases referenceCases s with overflow | ⟨w, success⟩
    · obtain ⟨t, fetched, mem, norm, bound⟩ := overflow_platform base s e (by omega) overflow
      have trace : fullTrace base s = overflowTrace base s := by simp [fullTrace, invalid, overflow]
      exact ⟨t, trace.symm ▸ fetched, mem, norm, trace.symm ▸ bound⟩
    · obtain ⟨t, fetched, mem, norm, bound⟩ := success_platform base s e w success
      have trace : fullTrace base s = successTrace base s := by simp [fullTrace, invalid, success]
      exact ⟨t, trace.symm ▸ fetched, mem, norm, trace.symm ▸ bound⟩

theorem equal : CoreExpected := by
  intro base s e
  obtain ⟨t,run,mem,done,bound⟩ := equal_platform base s e
  exact ⟨t,run,mem,done.normal,bound⟩

private theorem linked_equal (p : Linked.Profile) : LinkedExpected p := by
  refine ⟨Linked.load_preserved p, ?_⟩
  intro call s e returns
  obtain ⟨t, history, mem, norm, steps⟩ := equal call.actualEntry s e
  exact ⟨t, history, mem, norm, norm.1.trans returns, steps⟩

theorem linux_equal : LinkedExpected .linuxArm := linked_equal .linuxArm
theorem macos_equal : LinkedExpected .macosArm := linked_equal .macosArm
theorem windows_equal : LinkedExpected .windowsArm := linked_equal .windowsArm

theorem public_trace (base : Word) (s other : State)
    (values : inputs s = inputs other) (conn : ptr s 0 = ptr other 0)
    (space : ptr s 1 = ptr other 1) (out : ptr s 2 = ptr other 2) :
    fullTrace base s = fullTrace base other := by
  simp only [fullTrace, invalidTrace, successTrace, overflowTrace, routeTrace,
    values, conn, space, out]

theorem trace_access (base : Word) (s : State) :
    ∀ e ∈ fullTrace base s, permittedAccess (args s) e := by
  unfold fullTrace
  split
  · simp [invalidTrace, eventAt, permittedAccess, args]
  split
  · unfold successTrace routeTrace
    split <;> simp [eventAt, permittedAccess, args]
  · unfold overflowTrace routeTrace
    dsimp only
    split
    · simp [eventAt, permittedAccess, args]
    split
    · simp [eventAt, permittedAccess, args]
    split <;> split <;> (try split) <;> simp [eventAt, permittedAccess, args]

end Quic.PTOPeriodUncapped.ARM64
