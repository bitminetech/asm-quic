import Proofs.QuicShellCloseGeometry

namespace Quic.ShellClose
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key}

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

private theorem headSafe (g : Geometry a p) :
    ∀ e ∈ headPlan p a, e.safe a p := by
  cases a <;> simp only [headPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals repeat' first | apply g.cpuSafe <;> decide | apply And.intro

private theorem endSafe (g : Geometry a p) :
    ∀ e ∈ endPlan p a, e.safe a p := by
  cases a <;> simp only [endPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals repeat' first | apply g.cpuSafe <;> decide | apply And.intro

private theorem oneSafe (g : Geometry a p) {i : Nat} (bound : i < 4) (fd : Word) :
    ∀ e ∈ onePlan p i fd a, e.safe a p := by
  cases a <;> simp only [onePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe bound <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem loopSafe (g : Geometry a p) (i : Nat) (fds : List Word)
    (size : i + fds.length ≤ 4) : ∀ e ∈ loopPlan a p i fds, e.safe a p := by
  induction fds generalizing i with
  | nil => exact endSafe g
  | cons fd rest ih =>
    simp only [List.length_cons] at size
    rw [loopPlan,List.forall_mem_append]
    exact ⟨oneSafe g (by omega) fd,ih _ (by omega)⟩

theorem planSafe (g : Geometry a p) (fds : List Word) (size : fds.length ≤ 4) :
    ∀ e ∈ plan a p fds, e.safe a p := by
  rw [plan,List.forall_mem_append]
  exact ⟨headSafe g,loopSafe g 0 fds (by omega)⟩

private theorem loopLength (a : Profile) (p : Key) (i : Nat) (fds : List Word) :
    (loopPlan a p i fds).length ≤ 24 + 20 * fds.length := by
  induction fds generalizing i with
  | nil => cases a <;> simp only [loopPlan,endPlan,List.length_cons,List.length_nil] <;> decide
  | cons fd rest ih =>
    have bound : (onePlan p i fd a).length ≤ 20 := by
      cases a <;> simp only [onePlan,List.length_cons,List.length_nil] <;> decide
    have tail := ih (i+1)
    rw [loopPlan,List.length_append,List.length_cons]
    omega

theorem planLength (a : Profile) (p : Key) (fds : List Word) :
    (plan a p fds).length ≤ 48 + 20 * fds.length := by
  have bound : (headPlan p a).length ≤ 24 := by
    cases a <;> simp only [headPlan,List.length_cons,List.length_nil] <;> decide
  have tail := loopLength a p 0 fds
  rw [plan,List.length_append]
  omega

private theorem loopCalls (a : Profile) (p : Key) (i : Nat) (fds : List Word) :
    (loopPlan a p i fds).filterMap Action.call = requests (platform a) fds := by
  induction fds generalizing i with
  | nil => cases a <;> rfl
  | cons fd rest ih =>
    rw [loopPlan,List.filterMap_append,ih]
    cases a <;> rfl

theorem planCalls (a : Profile) (p : Key) (fds : List Word) :
    (plan a p fds).filterMap Action.call = requests (platform a) fds := by
  rw [plan,List.filterMap_append,loopCalls]
  cases a <;> rfl

theorem Model.within {m : Model a} {w : Resources}
    (h : m.plan = Quic.ShellClose.plan a) (g : Geometry a p) (ok : Permitted (platform a) w) :
    m.Within p w := by
  constructor
  · exact g
  · rw [h]; exact planSafe g _ ok.1
  · rw [h]; exact planLength _ _ _
  · rw [h]; exact planCalls _ _ _

end Quic.ShellClose
