import Proofs.QuicDerSigGetX86_64Formula

set_option maxRecDepth 10000

namespace Quic.DerSigGet.X86_64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero region callReturn)
open Quic.Put24.Contract (Load)

def Sites (p : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, e.pc ∈ offsetsX86_64.map (address p.entry)

theorem appendSites {p : Public} {a b : List Access} (ha : Sites p a) (hb : Sites p b) :
    Sites p (a ++ b) := by
  intro e he
  exact (List.mem_append.mp he).elim (ha e) (hb e)

theorem atSite (p : Public) {i : Nat} (hi : i ∈ offsetsX86_64) (a b) :
    Sites p [⟨address p.entry i, a, b⟩] := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst e
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

theorem capacitySites (p : Public) : Sites p (capacityTrace p) := by
  unfold capacityTrace
  split <;> intro e he
  all_goals
    simp only [List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact List.mem_map.mpr ⟨0, by decide, address_zero _⟩
      | exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem headerSites (p : Public) : Sites p (headerTrace p) := by
  have fixed : Sites p (saveTrace p) := by
    intro e he
    simp only [saveTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  have count : Sites p (countTrace p) := by
    unfold countTrace
    split <;> intro e he
    all_goals
      simp only [List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩
  unfold headerTrace
  apply appendSites (appendSites (appendSites (capacitySites p) fixed) count)
  split
  · exact fun _ member => False.elim (List.not_mem_nil member)
  · split
    all_goals
      intro e he
      simp only [tagTrace, lengthTrace, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem firstSetupSites (p : Public) : Sites p (firstSetupTrace p) := by
  intro e he
  simp only [firstSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem nextGateSites (p : Public) : Sites p (nextGateTrace p) := by
  intro e he
  simp only [nextGateTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem secondSetupSites (p : Public) : Sites p (secondSetupTrace p) := by
  intro e he
  simp only [secondSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem rejectMarkerSites (p : Public) : Sites p (rejectMarkerTrace p) :=
  atSite p (by decide : 193 ∈ offsetsX86_64) none none

theorem finishSites (p : Public) (accepted : Bool) : Sites p (finishTrace p accepted) := by
  cases accepted <;> intro e he
  all_goals
    simp only [finishTrace, rejectMarkerTrace, Bool.false_eq_true, if_false, if_true,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem publicationSites (p : Public) : Sites p (publicationTrace p) := by
  intro e he
  simp only [publicationTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem wrapperRunOfSites {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s t : X86.Cpu} {es : List Access} (run : Executes l.actualEntry (integerActual l) es s t)
    (sites : Sites (key (os := os) l g.cpu) es) : WrapperRun (os := os) l es s t := by
  refine ⟨run, ?_⟩
  intro e he
  obtain ⟨i, mem, eq⟩ : ∃ i ∈ offsetsX86_64, address l.actualEntry i = e.pc :=
    List.mem_map.mp (sites e he)
  rw [← eq]
  exact Quic.DerIntGet.contains_of_index _ (h.geometry.valid _ (by simp [key]))
    ((by decide : ∀ i ∈ offsetsX86_64, i < imageX86_64.length) i mem)

end Quic.DerSigGet.X86_64
