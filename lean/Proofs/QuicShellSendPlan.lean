import Expected.QuicShellSendPlan
import Proofs.QuicShellUDPGeometry

namespace Quic.ShellUDP.Send
open Quic.Put24.Contract (Profile)
variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Bound (a : Profile) (p : Key) (xs : List Action) (n : Nat) : Prop where
  safe : ∀ e ∈ xs, e.safe .send a p
  length : xs.length ≤ n

variable {xs ys : List Action} {n m : Nat}

theorem Bound.append (x : Bound a p xs n) (y : Bound a p ys m) :
    Bound a p (xs ++ ys) (n+m) :=
  ⟨List.forall_mem_append.mpr ⟨x.safe,y.safe⟩,by
    rw [List.length_append]; exact Nat.add_le_add x.length y.length⟩

theorem Bound.nil : Bound a p [] n := ⟨by simp, Nat.zero_le _⟩

theorem Bound.weaken (h : Bound a p xs n) (hi : n ≤ m) : Bound a p xs m :=
  ⟨h.safe,Nat.le_trans h.length hi⟩

theorem beginBound (g : Geometry .send a p) (ok : 24 ≤ p.extent) :
    Bound a p (beginPlan p a) 19 := by
  constructor
  · cases a <;> simp only [beginPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [beginPlan,List.length_cons,List.length_nil] <;> decide

theorem testBound (g : Geometry .send a p) :
    Bound a p (testPlan p a) 2 := by
  constructor
  · cases a <;> simp only [testPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [testPlan,List.length_cons,List.length_nil] <;> decide

theorem headerBound (g : Geometry .send a p) (off : Nat) (ok : off+16 ≤ p.extent) :
    Bound a p (headerPlan p off a) 6 := by
  constructor
  · cases a <;> simp only [headerPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [headerPlan,List.length_cons,List.length_nil] <;> decide

theorem socketBound (g : Geometry .send a p) (off : Nat) (ok : off+24 ≤ p.extent) :
    Bound a p (socketPlan p off a) 4 := by
  constructor
  · cases a <;> simp only [socketPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [socketPlan,List.length_cons,List.length_nil] <;> decide

theorem encodeBound (g : Geometry .send a p) (i : Nat) (ok : i < 4) :
    Bound a p (encodePlan p i a) 8 := by
  constructor
  · cases a <;> simp only [encodePlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [encodePlan,List.length_cons,List.length_nil] <;> decide

theorem payloadBound (g : Geometry .send a p) (off : Nat) (ok : off+64 ≤ p.extent) :
    Bound a p (payloadPlan p off a) 7 := by
  constructor
  · cases a <;> simp only [payloadPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [payloadPlan,List.length_cons,List.length_nil] <;> decide

theorem providerBound (g : Geometry .send a p) (q : Query) :
    Bound a p (providerPlan p q a) 5 := by
  constructor
  · cases a <;> simp only [providerPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [providerPlan,List.length_cons,List.length_nil] <;> decide

theorem backBound (g : Geometry .send a p) :
    Bound a p (backPlan p a) 1 := by
  constructor
  · cases a <;> simp only [backPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [backPlan,List.length_cons,List.length_nil] <;> decide

theorem finishBound (g : Geometry .send a p) :
    Bound a p (finishPlan p a) 16 := by
  constructor
  · cases a <;> simp only [finishPlan,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    all_goals
      repeat' first
        | apply g.cpuSafe <;> first | decide | (simp [Operand.check] <;> first | decide | omega)
        | apply g.trapSafe <;> decide
        | apply g.bridgeSafe <;> first | decide | simp [image]
        | exact True.intro
        | apply And.intro
  · cases a <;> simp only [finishPlan,List.length_cons,List.length_nil] <;> decide

end Quic.ShellUDP.Send
