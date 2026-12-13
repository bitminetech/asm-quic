import Proofs.QuicDerSigGetARM64Reject
import Proofs.QuicDerSigGetARM64Sizing

set_option maxRecDepth 10000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.Put24.Contract (Load)

def WrapperSites (p : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, ∃ i < 212, i % 4 = 0 ∧ e.pc = address p.entry i

theorem appendSites {p : Public} {es fs : List Access}
    (a : WrapperSites p es) (b : WrapperSites p fs) : WrapperSites p (es ++ fs) :=
  fun e h => (List.mem_append.mp h).elim (a e) (b e)

theorem fixedSite (p : Public) (i : Nat) (bound : i < 212) (aligned : i % 4 = 0) (read write : Option (Address × Nat)) :
    WrapperSites p [⟨address p.entry i, read, write⟩] := by
  intro e he
  have eq := List.mem_singleton.mp he
  subst e
  exact ⟨i, bound, aligned, rfl⟩

theorem headerSites (p : Public) : WrapperSites p (headerTrace p) := by
  unfold headerTrace
  repeat apply appendSites
  · intro e he
    simp [stackTrace] at he
    rcases he with rfl | rfl
    · exact ⟨0, by decide, by decide, (Quic.DerIntGet.address_zero _).symm⟩
    · exact ⟨4, by decide, by decide, rfl⟩
  · unfold capacityTrace
    apply appendSites
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      all_goals exact ⟨_, by decide, by decide, rfl⟩
    · split
      · simp [WrapperSites]
      · intro e he
        simp at he
        rcases he with rfl | rfl | rfl
        all_goals exact ⟨_, by decide, by decide, rfl⟩
  · intro e he
    simp [argTrace] at he
    rcases he with rfl | rfl
    all_goals exact ⟨_, by decide, by decide, rfl⟩
  · unfold countTrace
    apply appendSites
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      all_goals exact ⟨_, by decide, by decide, rfl⟩
    · split
      · simp [WrapperSites]
      · intro e he
        simp at he
        rcases he with rfl | rfl
        all_goals exact ⟨_, by decide, by decide, rfl⟩
  · split
    · simp [WrapperSites]
    · apply appendSites
      · intro e he
        simp [tagTrace] at he
        rcases he with rfl | rfl | rfl
        all_goals exact ⟨_, by decide, by decide, rfl⟩
      · split
        · intro e he
          simp [lengthTrace] at he
          rcases he with rfl | rfl | rfl | rfl
          all_goals exact ⟨_, by decide, by decide, rfl⟩
        · simp [WrapperSites]

theorem firstSetupSites (p : Public) : WrapperSites p (firstSetupTrace p) := by
  intro e he
  simp [firstSetupTrace] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, by decide, by decide, rfl⟩

theorem nextSites (p : Public) : WrapperSites p (nextTrace p) := by
  intro e he
  simp [nextTrace] at he
  rcases he with rfl | rfl
  all_goals exact ⟨_, by decide, by decide, rfl⟩

theorem secondSetupSites (p : Public) : WrapperSites p (secondSetupTrace p) := by
  intro e he
  simp [secondSetupTrace] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, by decide, by decide, rfl⟩

theorem finalCheckSites (p : Public) (matched : Bool) : WrapperSites p (finalCheckTrace p matched) := by
  unfold finalCheckTrace
  apply appendSites
  · intro e he
    simp at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, by decide, by decide, rfl⟩
  · split
    · intro e he
      simp at he
      rcases he with rfl | rfl
      all_goals exact ⟨_, by decide, by decide, rfl⟩
    · exact fixedSite p 188 (by decide) (by decide) _ _

theorem publicationSites (p : Public) : WrapperSites p (publicationTrace p ++ returnTrace p) := by
  intro e he
  simp [publicationTrace, returnTrace] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, by decide, by decide, rfl⟩

theorem wrapperNoEarlier {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {es : List Access} (sites : WrapperSites (key (os := os) l g.state) es) :
    ∀ e ∈ es, e.pc ≠ callReturn l := by
  let p := key (os := os) l g.state
  have valid : (region p.entry imageARM64.length).Valid := h.geometry.valid _ (by simp [p])
  intro e he ret
  obtain ⟨i, hi, _, pc⟩ := sites e he
  have inside : (region p.entry imageARM64.length).Contains e.pc := by
    rw [pc]
    exact Quic.DerIntGet.contains_of_index _ valid hi
  rw [ret] at inside
  exact h.geometry.returnOutside.1 inside

theorem rejectionSites (p : Public) : WrapperSites p (rejectHeaderTrace p) := by
  unfold rejectHeaderTrace
  rw [List.append_assoc (headerTrace p ++ _) (publicationTrace p) (returnTrace p)]
  exact appendSites (appendSites (headerSites p) (fixedSite p 188 (by decide) (by decide) _ _))
    (publicationSites p)

theorem sizingSites (p : Public) : WrapperSites p (sizingTrace p) := by
  intro e he
  by_cases need : p.foundCapacity < 8
  · simp [sizingTrace, capacityTrace, stackTrace, need] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, (Quic.DerIntGet.address_zero _).symm⟩
    all_goals exact ⟨_, by decide, by decide, rfl⟩
  · simp [sizingTrace, capacityTrace, stackTrace, need] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, (Quic.DerIntGet.address_zero _).symm⟩
    all_goals exact ⟨_, by decide, by decide, rfl⟩

theorem wrapperRunOfSites {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {es : List Access} {s t : State} (run : StableExecutes l.actualEntry (integerActual l) es s t)
    (sites : WrapperSites (key (os := os) l g.state) es) : WrapperRun (os := os) l es s t := by
  refine ⟨run.1, ?_⟩
  intro e he
  obtain ⟨i, hi, _, eq⟩ := sites e he
  let p := key (os := os) l g.state
  have valid : (region p.entry imageARM64.length).Valid := h.geometry.valid _ (by simp [p])
  rw [eq]
  exact Quic.DerIntGet.contains_of_index _ valid hi

end Quic.DerSigGet.ARM64
