import Expected.QuicShellReceivePlan
import Proofs.QuicShellReceiveGeometry

namespace Quic.ShellUDP.Receive
open Quic.Put24.Contract (Profile)
variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Bound (a : Profile) (p : Key) (xs : List Action) (n : Nat) : Prop where
  safe : ∀ e ∈ xs, e.safe .receive a p
  length : xs.length ≤ n

variable {xs ys : List Action} {n m : Nat}

theorem Bound.append (x : Bound a p xs n) (y : Bound a p ys m) :
    Bound a p (xs ++ ys) (n+m) :=
  ⟨List.forall_mem_append.mpr ⟨x.safe,y.safe⟩,by
    rw [List.length_append]; exact Nat.add_le_add x.length y.length⟩

theorem Bound.nil : Bound a p [] n := ⟨by simp, Nat.zero_le _⟩

theorem Bound.weaken (h : Bound a p xs n) (hi : n ≤ m) : Bound a p xs m :=
  ⟨h.safe,Nat.le_trans h.length hi⟩

theorem beginBound (g : Geometry .receive a p) :
    Bound a p (beginPlan p a) 17 := by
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

theorem testBound (g : Geometry .receive a p) :
    Bound a p (testPlan p a) 3 := by
  constructor
  · cases a <;> simp only [testPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [testPlan,List.length_cons,List.length_nil] <;> decide

theorem selectBound (g : Geometry .receive a p) (i : Nat) (idx : i < 4) :
    Bound a p (selectPlan p i a) 4 := by
  constructor
  · cases a <;> simp only [selectPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [selectPlan,List.length_cons,List.length_nil] <;> decide

theorem roomBound (g : Geometry .receive a p) (ok : 24 ≤ p.extent) :
    Bound a p (roomPlan p a) 8 := by
  constructor
  · cases a <;> simp only [roomPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [roomPlan,List.length_cons,List.length_nil] <;> decide

theorem prepareBound (g : Geometry .receive a p) :
    Bound a p (preparePlan p a) 11 := by
  constructor
  · cases a <;> simp only [preparePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [preparePlan,List.length_cons,List.length_nil] <;> decide

theorem providerBound (g : Geometry .receive a p) (q : Query) :
    Bound a p (providerPlan p q a) 5 := by
  constructor
  · cases a <;> simp only [providerPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [providerPlan,List.length_cons,List.length_nil] <;> decide

theorem resultBound (g : Geometry .receive a p) :
    Bound a p (resultPlan p a) 3 := by
  constructor
  · cases a <;> simp only [resultPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [resultPlan,List.length_cons,List.length_nil] <;> decide

theorem publishBound (g : Geometry .receive a p) (off : Nat) (ok : off+64 ≤ p.extent) :
    Bound a p (publishPlan p off a) 13 := by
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

theorem decodeBound (g : Geometry .receive a p) :
    Bound a p (decodePlan p a) 1 := by
  constructor
  · cases a <;> simp only [decodePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [decodePlan,List.length_cons,List.length_nil] <;> decide

theorem backBound (g : Geometry .receive a p) :
    Bound a p (backPlan p a) 1 := by
  constructor
  · cases a <;> simp only [backPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [backPlan,List.length_cons,List.length_nil] <;> decide

theorem failedBound (g : Geometry .receive a p) :
    Bound a p (failedPlan p a) 2 := by
  constructor
  · cases a <;> simp only [failedPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply cpuSafe g <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply trapSafe g <;> decide
        | apply bridgeSafe g <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [failedPlan,List.length_cons,List.length_nil] <;> decide

theorem finishBound (g : Geometry .receive a p) :
    Bound a p (finishPlan p a) 16 := by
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

end Quic.ShellUDP.Receive
