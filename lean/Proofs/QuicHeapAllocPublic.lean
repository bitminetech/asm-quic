import Proofs.QuicHeapAllocReference

namespace Quic.HeapAlloc.Registered

attribute [local irreducible] requestedOrder orders readLE

private theorem find_congr {α : Type} {f g : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x (List.mem_cons_self),
      ih (fun y mem => h y (List.mem_cons_of_mem x mem))]

set_option maxHeartbeats 1800000 in
theorem select_congr {a b : Bytes} {size n : Nat}
    (heads : ∀ k ∈ orders, readLE a (headField k) 8 = readLE b (headField k) 8) :
    select a size n = select b size n := by
  have noneSelect (mem : Bytes) (req : requestedOrder n = none) : select mem size n = none := by
    rw [select, req]
    rfl
  cases requested : requestedOrder n with
  | none => exact (noneSelect a requested).trans (noneSelect b requested).symm
  | some want =>
    unfold select
    rw [requested]
    let fa : Nat → Bool := fun k => decide (want ≤ k ∧ blockBytes k ≤ size ∧ readLE a (headField k) 8 ≠ noBlock)
    let fb : Nat → Bool := fun k => decide (want ≤ k ∧ blockBytes k ≤ size ∧ readLE b (headField k) 8 ≠ noBlock)
    change (orders.find? fa).bind (fun k => some (want, k, readLE a (headField k) 8)) =
      (orders.find? fb).bind (fun k => some (want, k, readLE b (headField k) 8))
    have tests : ∀ k ∈ orders, fa k = fb k := by
      intro k mem
      dsimp only [fa, fb]
      rw [heads k mem]
    have eq := @find_congr Nat fa fb orders tests
    rw [eq]
    generalize pick : orders.find? fb = chosen
    cases chosen with
    | none => rfl
    | some k =>
      change some (want, k, readLE a (headField k) 8) = some (want, k, readLE b (headField k) 8)
      rw [heads k (List.mem_of_find?_eq_some pick)]

theorem selected_public {m m' : Bytes} {p p' : Buffers}
    (eq : publicKey m p = publicKey m' p') :
    select (stateBytes m p) (readLE (stateBytes m p) heapSizeField 8) (requestWord m p) =
    select (stateBytes m' p') (readLE (stateBytes m' p') heapSizeField 8) (requestWord m' p') := by
  have req := congrArg Public.request eq
  have size := congrArg Public.heapSize eq
  have heads := congrArg Public.heads eq
  dsimp only [publicKey] at req size heads
  rw [req, size]
  exact select_congr (List.map_inj_left.mp heads)

end Quic.HeapAlloc.Registered
