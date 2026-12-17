import Expected.QuicShellWaitPlan
import Proofs.QuicShellTimeGeometry

namespace Quic.ShellTime.Wait
open Quic.Put24.Contract (Profile)
variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Bound (a : Profile) (p : Key) (xs : List Action) (n : Nat) : Prop where
  safe : ∀ e ∈ xs, e.safe .wait a p
  length : xs.length ≤ n

variable {xs ys : List Action} {n m : Nat}

theorem Bound.append (x : Bound a p xs n) (y : Bound a p ys m) :
    Bound a p (xs ++ ys) (n+m) :=
  ⟨List.forall_mem_append.mpr ⟨x.safe,y.safe⟩,by
    rw [List.length_append]; exact Nat.add_le_add x.length y.length⟩

theorem Bound.nil : Bound a p [] n := ⟨by simp, Nat.zero_le _⟩

theorem Bound.weaken (h : Bound a p xs n) (hi : n ≤ m) : Bound a p xs m :=
  ⟨h.safe,Nat.le_trans h.length hi⟩

theorem beginBound (g : Geometry .wait a p) :
    Bound a p (beginPlan p a) 19 := by
  constructor
  · cases a <;> simp only [beginPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [beginPlan,List.length_cons,List.length_nil] <;> decide

theorem monoBound (g : Geometry .wait a p) :
    Bound a p (monoPlan p a) 4 := by
  constructor
  · cases a <;> simp only [monoPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [monoPlan,List.length_cons,List.length_nil] <;> decide

theorem monoTestBound (g : Geometry .wait a p) :
    Bound a p (monoTestPlan p a) 2 := by
  constructor
  · cases a <;> simp only [monoTestPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [monoTestPlan,List.length_cons,List.length_nil] <;> decide

theorem readBound (g : Geometry .wait a p) :
    Bound a p (readPlan p a) 8 := by
  constructor
  · cases a <;> simp only [readPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [readPlan,List.length_cons,List.length_nil] <;> decide

theorem subtractBound (g : Geometry .wait a p) :
    Bound a p (subtractPlan p a) 3 := by
  constructor
  · cases a <;> simp only [subtractPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [subtractPlan,List.length_cons,List.length_nil] <;> decide

theorem expiredBound (g : Geometry .wait a p) :
    Bound a p (expiredPlan p a) 1 := by
  constructor
  · cases a <;> simp only [expiredPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [expiredPlan,List.length_cons,List.length_nil] <;> decide

theorem limitBound (g : Geometry .wait a p) :
    Bound a p (limitPlan p a) 4 := by
  constructor
  · cases a <;> simp only [limitPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [limitPlan,List.length_cons,List.length_nil] <;> decide

theorem clampBound (g : Geometry .wait a p) :
    Bound a p (clampPlan p a) 1 := by
  constructor
  · cases a <;> simp only [clampPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [clampPlan,List.length_cons,List.length_nil] <;> decide

theorem convertBound (g : Geometry .wait a p) :
    Bound a p (convertPlan p a) 6 := by
  constructor
  · cases a <;> simp only [convertPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [convertPlan,List.length_cons,List.length_nil] <;> decide

theorem countBound (g : Geometry .wait a p) :
    Bound a p (countPlan p a) 2 := by
  constructor
  · cases a <;> simp only [countPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [countPlan,List.length_cons,List.length_nil] <;> decide

theorem testBound (g : Geometry .wait a p) :
    Bound a p (testPlan p a) 2 := by
  constructor
  · cases a <;> simp only [testPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [testPlan,List.length_cons,List.length_nil] <;> decide

theorem slotBound (g : Geometry .wait a p) (i : Nat) (hi : i < 4) :
    Bound a p (slotPlan p i a) 12 := by
  constructor
  · cases a <;> simp only [slotPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | simp [Operand.check,frameSize,image] <;> omega
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [slotPlan,List.length_cons,List.length_nil] <;> decide

theorem emptyBound (g : Geometry .wait a p) :
    Bound a p (emptyPlan p a) 2 := by
  constructor
  · cases a <;> simp only [emptyPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [emptyPlan,List.length_cons,List.length_nil] <;> decide

theorem setupBound (g : Geometry .wait a p) :
    Bound a p (setupPlan p a) 6 := by
  constructor
  · cases a <;> simp only [setupPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [setupPlan,List.length_cons,List.length_nil] <;> decide

theorem pollBound (g : Geometry .wait a p) (q : Query) :
    Bound a p (pollPlan p q a) 4 := by
  constructor
  · cases a <;> simp only [pollPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [pollPlan,List.length_cons,List.length_nil] <;> decide

theorem checkBound (g : Geometry .wait a p) :
    Bound a p (checkPlan p a) 2 := by
  constructor
  · cases a <;> simp only [checkPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [checkPlan,List.length_cons,List.length_nil] <;> decide

theorem napBound (g : Geometry .wait a p) :
    Bound a p (napPlan p a) 2 := by
  constructor
  · cases a <;> simp only [napPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [napPlan,List.length_cons,List.length_nil] <;> decide

theorem pauseBound (g : Geometry .wait a p) (q : Query) :
    Bound a p (pausePlan p q a) 4 := by
  constructor
  · cases a <;> simp only [pausePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [pausePlan,List.length_cons,List.length_nil] <;> decide

theorem successBound (g : Geometry .wait a p) :
    Bound a p (successPlan p a) 1 := by
  constructor
  · cases a <;> simp only [successPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [successPlan,List.length_cons,List.length_nil] <;> decide

theorem restoreBound (g : Geometry .wait a p) :
    Bound a p (restorePlan p a) 15 := by
  constructor
  · cases a <;> simp only [restorePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> decide
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [restorePlan,List.length_cons,List.length_nil] <;> decide


theorem iterationsBound (g : Geometry .wait a p) (i : Nat) (hi : i ≤ 4) :
    Bound a p (iterations a p i) (i*14) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    exact (((ih (by omega)).append (testBound g)).append
      (slotBound g i hi)).weaken (by omega)

theorem durationBound (g : Geometry .wait a p) (d t) :
    Bound a p (durationPath a p d t) 25 := by
  unfold durationPath
  refine (((((((readBound g).append (subtractBound g)).append (m := 1) ?_).append
    (limitBound g)).append (m := 1) ?_).append (convertBound g)).append (countBound g))
  · split
    · exact expiredBound g
    · exact .nil
  · split
    · exact .nil
    · exact clampBound g

theorem finishBound (g : Geometry .wait a p) : Bound a p (finishPath a p) 16 :=
  (successBound g).append (restoreBound g)

theorem dispatchBound (g : Geometry .wait a p) (q qs) :
    Bound a p (dispatch a p q qs) 34 := by
  have rest (r) : Bound a p (napPath a p r) 6 := (napBound g).append (pauseBound g r)
  unfold dispatch
  refine Bound.append (n := 18) ?_ (finishBound g)
  split
  · exact (rest q).weaken (by decide)
  · refine (((setupBound g).append (pollBound g q)).append (checkBound g)).append (m := 6) ?_
    cases qs with
    | nil => exact .nil
    | cons x xs => exact rest x.1

theorem planBound (g : Geometry .wait a p) (d vs) :
    Bound a p (plan a p d vs) 144 := by
  cases vs with
  | nil => exact .nil
  | cons x xs =>
    rcases x with ⟨q,v⟩
    rw [plan]
    refine (((beginBound g).append (monoBound g)).append (monoTestBound g)).append (m := 119) ?_
    cases xs with
    | nil => exact (finishBound g).weaken (by decide)
    | cons y ys =>
      rcases y with ⟨r,w⟩
      rw [afterMono]
      have rep := (iterationsBound g _ (Nat.min_le_right (sockets r) 4)).weaken
        (show min (sockets r) 4 * 14 ≤ 56 by omega)
      exact ((((durationBound g _ _).append rep).append (testBound g)).append
        (emptyBound g)).append (dispatchBound g r ys)

theorem within {model : Model .wait a} (h : model.plan = plan a) (g : Geometry .wait a p)
    (w : Input .wait (platform a)) : model.Within p w := by
  have bound := planBound g w.deadline (w.script.map Command.expose)
  refine ⟨g,?_,?_⟩ <;> rw [Model.actions,h]
  · exact bound.safe
  · exact Nat.le_trans bound.length (by omega)

end Quic.ShellTime.Wait
