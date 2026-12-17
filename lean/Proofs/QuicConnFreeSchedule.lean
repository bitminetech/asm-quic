import Proofs.QuicConnFreeSpaces

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.StreamFree (shape Shape update)
open Quic.ConnFree.Registered (fuel)

variable {l : Layout} {f : Fields} {ss : List Member}

noncomputable def directOps (n : Nat) (l : Layout) (f : Fields) (s : Shape) : List Action :=
  openOps n f s ++
  pairOps n f 0 (changeShape n s (openEffects f)) ++
  pairOps n f 1 (changeShape n s (openEffects f ++ pair l f 0)) ++
  pairOps n f 2 (changeShape n s (openEffects f ++ pair l f 0 ++ pair l f 1))

noncomputable def streamOps (n : Nat) : Shape → List Member → List Action
  | _, [] => [.exit]
  | sh, s :: rest => .stream s rest sh :: streamOps n (update n sh s.blocks) rest

noncomputable def schedule (n : Nat) (l : Layout) (f : Fields) (s : Shape) (ss : List Member) :=
  directOps n l f s ++ (.head :: streamOps n (changeShape n s (effects l f)) ss)

theorem Execute.direct (r : Execute n h (effects l f) k) (input : Input l h f ss) :
    Plan l n f .enter m (directOps n l f (shape h)) .head u := by
  obtain ⟨_, _, init, rest⟩ := Execute.split (left := openEffects f)
    (right := pair l f 0 ++ (pair l f 1 ++ pair l f 2)) r
  obtain ⟨_, _, zero, tail⟩ := Execute.split (left := pair l f 0)
    (right := pair l f 1 ++ pair l f 2) rest
  obtain ⟨_, _, one, two⟩ := tail.split
  have p := prior_open l f
  have beforeOne := init.append zero
  have beforeTwo := beforeOne.append one
  unfold directOps
  rw [init.updated, beforeOne.updated, beforeTwo.updated]
  have start := init.opening input
  have a := init.space (i := 0) zero input (by decide) p
  have b := beforeOne.space (i := 1) one input (by decide) (p.more f)
  have c := beforeTwo.space (i := 2) two input (by decide) ((p.more f).more f)
  exact ((start.append a).append b).append c

theorem Walk.plan (f : Fields) (r : Walk l n h ss k) :
    Plan l n f (.loop (first ss)) m (streamOps n (shape h) ss) .returned (finish l u) := by
  induction r with
  | nil d => exact .cons .exit (.nil _ _)
  | cons input step _ ih =>
    rw [streamOps, step.shapeEq]
    exact .cons (.stream input step) ih

theorem scheduled (input : Input l h f ss) :
    ∃ out, Plan l n f .enter m (schedule n l f (shape h) ss) .returned out ∧
      Result l n f ss m out ∧ ∃ g : Heap out n, Transfer h g (owned l f ss) := by
  obtain ⟨out, run, result, owner⟩ := total input
  refine ⟨out, ?_, result, owner⟩
  cases run with
  | done pre walk =>
    have dir := pre.ready input
    unfold schedule
    rw [pre.updated]
    exact (pre.direct input).append (.cons (.head dir.links.front_eq) (walk.plan f))

def charge : Action → Nat
  | .enter => 24
  | .inspect => 16
  | .call .. => 2424
  | .spaces => 4
  | .clear _ => 8
  | .head => 4
  | .stream s _ _ => 224 + 2424 * s.blocks.length
  | .exit => 40

theorem stream_cost (n : Nat) (s : Shape) (ss : List Member) :
    ((streamOps n s ss).map charge).sum =
      40 + 224 * ss.length + 2424 * (ss.flatMap Member.blocks).length := by
  induction ss generalizing s with
  | nil => simp [streamOps, charge]
  | cons a rest ih =>
    rw [streamOps, List.map_cons, List.sum_cons, ih, List.flatMap_cons,
      List.length_append, List.length_cons]
    simp only [charge]
    omega

theorem budget (n : Nat) (l : Layout) (f : Fields) (s : Shape) (ss : List Member) :
    ((schedule n l f s ss).map charge).sum ≤ fuel ss := by
  have cost : ((sentOps n f (changeShape n s [.release f.tls])).map charge).sum ≤ 4848 := by
    unfold sentOps
    split
    · simp
    · split <;> simp [charge]
  simp only [schedule, directOps, openOps, pairOps, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, charge, stream_cost, fuel]
  omega

end Quic.ConnFree
