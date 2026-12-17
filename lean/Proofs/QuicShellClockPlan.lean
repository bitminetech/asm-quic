import Proofs.QuicShellTimeGeometry

namespace Quic.ShellTime.Clock
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def SafeList (a : Profile) (p : Key) (xs : List Action) :=
  ∀ e ∈ xs, e.safe .clock a p

theorem safeAppend {xs ys} (hx : SafeList a p xs) (hy : SafeList a p ys) :
    SafeList a p (xs ++ ys) := List.forall_mem_append.mpr ⟨hx,hy⟩

private theorem beginSafe (g : Geometry .clock a p) :
    SafeList a p (beginPlan p a) := by
  unfold SafeList
  cases a <;> simp only [beginPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem monoSafe (g : Geometry .clock a p) :
    SafeList a p (monoPlan p a) := by
  unfold SafeList
  cases a <;> simp only [monoPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem monoTestSafe (g : Geometry .clock a p) :
    SafeList a p (monoTestPlan p a) := by
  unfold SafeList
  cases a <;> simp only [monoTestPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem wallSetupSafe (g : Geometry .clock a p) :
    SafeList a p (wallSetupPlan p a) := by
  unfold SafeList
  cases a <;> simp only [wallSetupPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem wallSafe (g : Geometry .clock a p) :
    SafeList a p (wallPlan p a) := by
  unfold SafeList
  cases a <;> simp only [wallPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem wallTestSafe (g : Geometry .clock a p) :
    SafeList a p (wallTestPlan p a) := by
  unfold SafeList
  cases a <;> simp only [wallTestPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem randomSetupSafe (g : Geometry .clock a p) :
    SafeList a p (randomSetupPlan p a) := by
  unfold SafeList
  cases a <;> simp only [randomSetupPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem askSafe (g : Geometry .clock a p) :
    SafeList a p (askPlan p a) := by
  unfold SafeList
  cases a <;> simp only [askPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem giveSafe (g : Geometry .clock a p) (q : Query) :
    SafeList a p (givePlan p q a) := by
  unfold SafeList
  cases a <;> simp only [givePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem checkSafe (g : Geometry .clock a p) :
    SafeList a p (checkPlan p a) := by
  unfold SafeList
  cases a <;> simp only [checkPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem nextReadSafe (g : Geometry .clock a p) :
    SafeList a p (nextReadPlan p a) := by
  unfold SafeList
  cases a <;> simp only [nextReadPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem successSafe (g : Geometry .clock a p) :
    SafeList a p (successPlan p a) := by
  unfold SafeList
  cases a <;> simp only [successPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem failureSafe (g : Geometry .clock a p) :
    SafeList a p (failurePlan p a) := by
  unfold SafeList
  cases a <;> simp only [failurePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem restoreSafe (g : Geometry .clock a p) :
    SafeList a p (restorePlan p a) := by
  unfold SafeList
  cases a <;> simp only [restorePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  all_goals
    repeat' first
      | apply g.cpuSafe <;> decide
      | apply g.trapSafe <;> decide
      | apply g.bridgeSafe <;> first | decide | simp [image]
      | exact True.intro
      | apply And.intro

private theorem failSafe (g : Geometry .clock a p) :
    SafeList a p (failPath a p) := safeAppend (failureSafe g) (restoreSafe g)

private theorem okSafe (g : Geometry .clock a p) :
    SafeList a p (okPath a p) := safeAppend (successSafe g) (restoreSafe g)

private theorem randomSafe (g : Geometry .clock a p) (xs) :
    SafeList a p (randomPath a p xs) := by
  induction xs with
  | nil => exact okSafe g
  | cons x xs ih =>
    obtain ⟨q,v⟩ := x
    simp only [randomPath]
    refine safeAppend (safeAppend (safeAppend (askSafe g) (giveSafe g q)) (checkSafe g)) ?_
    cases v <;> first | exact failSafe g | exact safeAppend (nextReadSafe g) ih

theorem planSafe (g : Geometry .clock a p) (d xs) :
    SafeList a p (plan a p d xs) := by
  cases xs with
  | nil => simp [SafeList,plan]
  | cons x xs =>
    rw [plan]
    refine safeAppend (safeAppend (safeAppend (beginSafe g) (monoSafe g)) (monoTestSafe g)) ?_
    cases xs with
    | nil => exact failSafe g
    | cons y ys =>
      rw [afterMono]
      refine safeAppend (safeAppend (safeAppend (wallSetupSafe g) (wallSafe g)) (wallTestSafe g)) ?_
      cases ys with
      | nil => exact failSafe g
      | cons z zs => exact safeAppend (randomSetupSafe g) (randomSafe g _)

private theorem endings (a : Profile) (p : Key) :
    (failPath a p).length ≤ 24 ∧ (okPath a p).length ≤ 24 := by
  cases a <;> simp only [failPath,okPath,failurePlan,successPlan,restorePlan,
    List.length_append,List.length_cons,List.length_nil] <;> decide

private theorem randomLength (a : Profile) (p : Key) (xs) :
    (randomPath a p xs).length ≤ 24 + 16*xs.length := by
  induction xs with
  | nil => exact (endings a p).2
  | cons x xs ih =>
    obtain ⟨q,v⟩ := x
    have chunk : (askPlan p a).length + (givePlan p q a).length +
        (checkPlan p a).length + (nextReadPlan p a).length ≤ 16 := by
      cases a <;> simp only [askPlan,givePlan,checkPlan,nextReadPlan,
        List.length_cons,List.length_nil] <;> decide
    have fail := (endings a p).1
    simp only [randomPath,List.length_cons]
    cases v <;> simp only [List.length_append] <;> omega

theorem planLength (a : Profile) (p : Key) (d xs) :
    (plan a p d xs).length ≤ 192 + 16 * xs.length := by
  have before : (beginPlan p a).length + (monoPlan p a).length +
      (monoTestPlan p a).length + (wallSetupPlan p a).length + (wallPlan p a).length +
      (wallTestPlan p a).length + (randomSetupPlan p a).length ≤ 64 := by
    cases a <;> simp only [beginPlan,monoPlan,monoTestPlan,wallSetupPlan,wallPlan,
      wallTestPlan,randomSetupPlan,List.length_cons,List.length_nil] <;> decide
  have fail := (endings a p).1
  cases xs with
  | nil => simp [plan]
  | cons x xs =>
    rw [plan]
    cases xs with
    | nil => simp only [afterMono,List.length_append,List.length_cons,List.length_nil]; omega
    | cons y ys =>
      rw [afterMono]
      cases ys with
      | nil => simp only [afterWall,List.length_append,List.length_cons,List.length_nil]; omega
      | cons z zs =>
        have rand := randomLength a p (z :: zs)
        simp only [afterWall,List.length_append,List.length_cons] at rand ⊢
        omega

theorem within {m : Model .clock a} (h : m.plan = plan a) (g : Geometry .clock a p)
    (w : Input .clock (platform a)) : m.Within p w := by
  constructor
  · exact g
  · unfold Model.actions
    rw [h]
    exact planSafe g _ _
  · unfold Model.actions
    rw [h,← w.queries,List.length_map,← List.length_map (f := Command.expose) (as := w.script)]
    exact planLength _ _ _ _

end Quic.ShellTime.Clock
