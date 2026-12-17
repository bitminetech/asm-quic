import Expected.QuicShellBindPlan
import Proofs.QuicShellBindGeometry

namespace Quic.ShellUDP.Bind
open Quic.Put24.Contract (Profile)
variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

structure Bound (a : Profile) (p : Key) (xs : List Action) (n : Nat) : Prop where
  safe : ∀ e ∈ xs, e.safe .bind a p
  length : xs.length ≤ n

variable {xs ys : List Action} {n m : Nat}

theorem Bound.append (x : Bound a p xs n) (y : Bound a p ys m) :
    Bound a p (xs ++ ys) (n+m) :=
  ⟨List.forall_mem_append.mpr ⟨x.safe,y.safe⟩,by
    rw [List.length_append]; exact Nat.add_le_add x.length y.length⟩

theorem Bound.nil : Bound a p [] n := ⟨by simp, Nat.zero_le _⟩

theorem Bound.weaken (h : Bound a p xs n) (hi : n ≤ m) : Bound a p xs m :=
  ⟨h.safe,Nat.le_trans h.length hi⟩

theorem beginBound (g : Geometry .bind a p) :
    Bound a p (beginPlan p a) 21 := by
  constructor
  · cases a <;> simp only [beginPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [beginPlan,List.length_cons,List.length_nil] <;> decide

theorem initializeBound (g : Geometry .bind a p) :
    Bound a p (initializePlan p a) 6 := by
  constructor
  · cases a <;> simp only [initializePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [initializePlan,List.length_cons,List.length_nil] <;> decide

theorem socketBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (socketPlan p q a) 16 := by
  constructor
  · cases a <;> simp only [socketPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [socketPlan,List.length_cons,List.length_nil] <;> decide

theorem savedBound (g : Geometry .bind a p) :
    Bound a p (savedPlan p a) 1 := by
  constructor
  · cases a <;> simp only [savedPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [savedPlan,List.length_cons,List.length_nil] <;> decide

theorem familyBound (g : Geometry .bind a p) :
    Bound a p (familyPlan p a) 3 := by
  constructor
  · cases a <;> simp only [familyPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [familyPlan,List.length_cons,List.length_nil] <;> decide

theorem onlyBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (onlyPlan p q a) 13 := by
  constructor
  · cases a <;> simp only [onlyPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [onlyPlan,List.length_cons,List.length_nil] <;> decide

theorem recvBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (recvPlan p q a) 13 := by
  constructor
  · cases a <;> simp only [recvPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [recvPlan,List.length_cons,List.length_nil] <;> decide

theorem sendBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (sendPlan p q a) 10 := by
  constructor
  · cases a <;> simp only [sendPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [sendPlan,List.length_cons,List.length_nil] <;> decide

theorem encodeBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (encodePlan p q a) 5 := by
  constructor
  · cases a <;> simp only [encodePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [encodePlan,List.length_cons,List.length_nil] <;> decide

theorem attachBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (attachPlan p q a) 9 := by
  constructor
  · cases a <;> simp only [attachPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [attachPlan,List.length_cons,List.length_nil] <;> decide

theorem nameBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (namePlan p q a) 11 := by
  constructor
  · cases a <;> simp only [namePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [namePlan,List.length_cons,List.length_nil] <;> decide

theorem publishBound (g : Geometry .bind a p) (i : Nat) (q : Query) (idx : i < 4) :
    Bound a p (publishPlan p i q a) 10 := by
  constructor
  · cases a <;> simp only [publishPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [publishPlan,List.length_cons,List.length_nil] <;> decide

theorem copyBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (copyPlan p q a) 8 := by
  constructor
  · cases a <;> simp only [copyPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [copyPlan,List.length_cons,List.length_nil] <;> decide

theorem successBound (g : Geometry .bind a p) :
    Bound a p (successPlan p a) 2 := by
  constructor
  · cases a <;> simp only [successPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [successPlan,List.length_cons,List.length_nil] <;> decide

theorem closeBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (closePlan p q a) 8 := by
  constructor
  · cases a <;> simp only [closePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [closePlan,List.length_cons,List.length_nil] <;> decide

theorem failureBound (g : Geometry .bind a p) :
    Bound a p (failurePlan p a) 1 := by
  constructor
  · cases a <;> simp only [failurePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [failurePlan,List.length_cons,List.length_nil] <;> decide

theorem finishBound (g : Geometry .bind a p) :
    Bound a p (finishPlan p a) 15 := by
  constructor
  · cases a <;> simp only [finishPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [finishPlan,List.length_cons,List.length_nil] <;> decide

theorem socket4Bound (g : Geometry .bind a p) (q : Query) :
    Bound a p (socket4Plan p q a) 16 := by
  constructor
  · cases a <;> simp only [socket4Plan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [socket4Plan,List.length_cons,List.length_nil] <;> decide

theorem modeBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (modePlan p q a) 12 := by
  constructor
  · cases a <;> simp only [modePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [modePlan,List.length_cons,List.length_nil] <;> decide

theorem flagBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (flagPlan p q a) 11 := by
  constructor
  · cases a <;> simp only [flagPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [flagPlan,List.length_cons,List.length_nil] <;> decide

theorem startupBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (startupPlan p q a) 4 := by
  constructor
  · cases a <;> simp only [startupPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [startupPlan,List.length_cons,List.length_nil] <;> decide

theorem ioctlBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (ioctlPlan p q a) 11 := by
  constructor
  · cases a <;> simp only [ioctlPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [ioctlPlan,List.length_cons,List.length_nil] <;> decide

theorem resetBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (resetPlan p q a) 5 := by
  constructor
  · cases a <;> simp only [resetPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [resetPlan,List.length_cons,List.length_nil] <;> decide

theorem cleanupBound (g : Geometry .bind a p) (q : Query) :
    Bound a p (cleanupPlan p q a) 6 := by
  constructor
  · cases a <;> simp only [cleanupPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [cleanupPlan,List.length_cons,List.length_nil] <;> decide

end Quic.ShellUDP.Bind
