import Proofs.QuicDerSigGetRISCV64Path

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Quic.DerSigGet.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address callReturn region)

def Sites (p : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, e.pc ∈ offsetsRISCV64.map (address p.entry)

theorem appendSites {p es fs} (a : Sites p es) (b : Sites p fs) : Sites p (es ++ fs) :=
  fun e he => (List.mem_append.mp he).elim (a e) (b e)

theorem capacitySites (p : Public) : Sites p (capacityTrace p) := by
  unfold capacityTrace
  split <;> intro e he
  · simp [prologueTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  · simp [prologueTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem headerSites (p : Public) : Sites p (headerTrace p) := by
  unfold headerTrace
  refine appendSites (appendSites (appendSites (capacitySites p) ?_) ?_) ?_
  · intro e he
    simp only [saveArgsTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  · unfold countTrace
    split <;> intro e he
    · simp at he
      rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
    · simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  · split
    · exact fun _ he => False.elim (List.not_mem_nil he)
    · unfold sequenceTrace
      apply appendSites
      · intro e he
        simp only [tagTrace, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
      · split
        · intro e he
          simp only [lengthTrace, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
        · exact fun _ he => False.elim (List.not_mem_nil he)

theorem firstCallSites (p : Public) : Sites p (firstCallTrace p) := by
  apply appendSites (appendSites (headerSites p) ?_)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact List.mem_map.mpr ⟨124, by decide, rfl⟩
  · intro e he
    simp only [firstSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem nextSites (p : Public) : Sites p (nextTrace p) := by
  intro e he
  simp only [nextTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem secondCallSites (p : Public) : Sites p (secondCallTrace p) := by
  apply appendSites (appendSites (nextSites p) ?_)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact List.mem_map.mpr ⟨160, by decide, rfl⟩
  · intro e he
    simp only [secondSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem sizingSites (p : Public) : Sites p (sizingTrace p) := by
  unfold sizingTrace
  refine appendSites (appendSites (capacitySites p) ?_) ?_
  all_goals
    intro e he
    simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    first
    | rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
    | rcases he with rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem rejectSites (p : Public) : Sites p (rejectTrace p) := by
  intro e he
  simp only [rejectTrace, publicationTrace, returnTrace, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem finishSites (p : Public) (done : Prop) [Decidable done] :
    Sites p (endTrace p ++ if done then successTrace p else rejectTrace p) := by
  apply appendSites
  · intro e he
    simp only [endTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  · split
    · intro e he
      simp only [successTrace, publicationTrace, returnTrace, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact List.mem_map.mpr ⟨_, by decide, rfl⟩
    · exact rejectSites p

theorem wrapperRunOfSites {l g es s t} (h : Loaded l g) (run : Executes es s t)
    (sites : Sites (key l g) es) : WrapperRun l es s t := by
  refine ⟨run, ?_⟩
  intro e he
  obtain ⟨i, mem, eq⟩ := List.mem_map.mp (sites e he)
  have bound := (by decide : ∀ i ∈ offsetsRISCV64, i < imageRISCV64.length) i mem
  rw [← eq]
  exact Quic.DerIntGet.contains_of_index _ (h.geometry.valid _ (by simp [key])) bound

end Quic.DerSigGet.RISCV64
