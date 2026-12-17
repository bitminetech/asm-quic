import Proofs.QuicConnFreePlan

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamFree (Shape shape update)

variable {l : Layout} {f : Fields} {ss : List Member} {es more : List Effect}

theorem Execute.append (a : Execute n h es k) (b : Execute n k more g) :
    Execute n h (es ++ more) g := by
  induction a with
  | nil => exact b
  | skip _ ih => exact .skip (ih b)
  | release pick _ ih => exact .release pick (ih b)
  | clear fit _ ih => exact .clear fit (ih b)

noncomputable def changeShape (n : Nat) (s : Shape) (es : List Effect) :=
  update n s (es.flatMap Effect.blocks)

theorem Execute.updated (a : Execute n h es k) :
    changeShape n (shape h) es = shape k := a.result.2.shapeEq

theorem Execute.afterTLS (a : Execute n h [.release f.tls] k) (input : Input l h f ss) :
    RingRead l n f u := by
  have fld := input.fields
  have bounds := Layout.bounds input.directory.bounds
  have read {q} (lo : fixedBytes ≤ q) (hi : q + 8 ≤ h.start) : readLE u q 8 = readLE m q 8 :=
    a.read (Or.inr ⟨lo, hi⟩) (by intro p mem; simp at mem)
  refine ⟨(read (q := l.sent) (by unfold Layout.sent; omega)
    (by unfold Layout.sent; omega)).trans fld.ring, ?_⟩
  intro present
  obtain ⟨cap, old, b, pick, fit⟩ := fld.trailer present
  have reserved : f.ring ∉ [Effect.release f.tls].flatMap Effect.blocks := by
    have mem : f.ring ∈ f.sentBlocks.flatMap Effect.blocks := by
      unfold Fields.sentBlocks
      rw [if_neg present, List.flatMap_append]
      exact List.mem_append_right _ (by simp [Effect.blocks, present])
    have disjoint := (List.nodup_append.mp (show
      ((effects l f).flatMap Effect.blocks ++ ss.flatMap Member.blocks).Nodup from input.separate)).1
    simp only [effects, List.flatMap_append, List.append_assoc] at disjoint
    exact apart disjoint (List.mem_append_left _ mem)
  have safe := (a.result.2.preserve pick reserved).2
  obtain ⟨hb, _, address⟩ := allocatedBlock_spec pick
  have endBlock := (h.headers b hb).2.2.2.1
  have endHeap := h.containsHeap.2
  have base := h.startAligned
  have align := (block_bounds h hb).1
  unfold payloadOffset headerBytes at address
  refine ⟨(read (q := l.cap) (by unfold Layout.cap; omega)
    (by unfold Layout.cap; omega)).trans cap, (safe _ _ ?_ ?_).trans old, ?_, ?_⟩
  all_goals unfold Fields.descriptor at *; omega

noncomputable def sentOps (n : Nat) (f : Fields) (s : Shape) : List Action :=
  if f.ring = 0 then []
  else if f.history = 0 then [.call .ring 0 f.ring s]
  else [.call .history 0 f.history s,
    .call .ring 0 f.ring (changeShape n s [.release f.history])]

theorem Execute.sent (l : Layout) (r : Execute n h f.sentBlocks k) :
    Plan l n f (sentBranch f) m (sentOps n f (shape h)) .token u := by
  unfold Fields.sentBlocks at r
  unfold sentBranch sentOps
  by_cases absent : f.ring = 0
  · rw [if_pos absent] at r ⊢
    rw [if_pos absent]
    cases r
    exact .nil _ _
  rw [if_neg absent] at r ⊢
  rw [if_neg absent]
  by_cases noHistory : f.history = 0
  · rw [if_pos noHistory] at r ⊢
    rw [if_pos noHistory]
    exact .cons (r.call .ring) (.nil _ _)
  rw [if_neg noHistory] at r ⊢
  rw [if_neg noHistory]
  obtain ⟨_, _, first, second⟩ := r.split
  rw [first.updated]
  exact .cons (first.call .history) (.cons (second.call .ring) (.nil _ _))

end Quic.ConnFree
