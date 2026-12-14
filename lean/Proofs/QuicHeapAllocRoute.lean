import Proofs.QuicHeapAllocWalk

namespace Quic.HeapAlloc.Registered
open Quic.Baseline

attribute [local irreducible] readLE select requestedOrder
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {p : Buffers} {m : Bytes}

def early (want k : Nat) : List Segment :=
  .initialize :: (sizeRoute 6 want ++ scanRoute want k)

def chosenRoute (start want k offset next : Nat) : List Segment :=
  early want k ++ [.unlink start k offset next] ++ splitRoute start offset want k ++
    [.allocate (start+offset),.finish]

def decision (data : Public) (choice : Option (Nat × Nat × Nat)) : List Segment :=
  if data.heapSize < data.request + 16 then [.guard,.clear,.finish]
  else
    match choice with
    | none =>
      let top := data.heapSize.log2
      early ((requestedOrder data.request).getD 6) top ++ [.exhausted top,.clear,.finish]
    | some (want,k,offset) => chosenRoute data.heapStart want k offset (data.selectedNext.getD noBlock)

def route (m : Bytes) (p : Buffers) : List Segment :=
  decision (publicKey m p) (select (stateBytes m p) (packed p m heapSizeField) (requestWord m p))

theorem sameRoute {u : Bytes} {q : Buffers} (same : publicKey m p = publicKey u q) :
    route m p = route u q := by
  unfold route packed
  rw [same,selected_public same]

theorem budget_append (xs ys : List Segment) :
    budget (xs ++ ys) = budget xs + budget ys := by
  simp [budget,List.sum_append]

theorem budget_map (f : Nat → Segment) (cost : Nat) (k : ∀ i, (f i).limit = cost)
    (xs : List Nat) : budget (xs.map f) = xs.length * cost := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    change (f x).limit + budget (xs.map f) = (xs.length + 1) * cost
    rw [ih,k,Nat.succ_mul,Nat.add_comm]

theorem early_budget (want k : Nat) :
    budget (early want k) = 8 + ((want-6)*5 + 5 + (k-want)*8) := by
  have grow (n : Nat) : budget (List.replicate n Segment.grow) = n*5 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change 5 + budget (List.replicate n Segment.grow) = _
      rw [ih]; omega
  change 8 + budget (sizeRoute 6 want ++ scanRoute want k) = _
  rw [budget_append,sizeRoute,budget_append,grow,scanRoute,budget_map _ 8 (by intro; rfl),List.length_range']
  rfl

theorem success_budget (start want k offset next : Nat) (min : 6 ≤ want) (lo : want ≤ k) (hi : k < 64) :
    budget (chosenRoute start want k offset next) ≤ 1400 := by
  rw [chosenRoute,budget_append,budget_append,budget_append,early_budget,splitRoute,
      budget_map _ 14 (by intro; rfl),splitList,List.length_reverse,List.length_map,List.length_range]
  change 8 + ((want-6)*5 + 5 + (k-want)*8) + 14 + (k-want)*14 + 13 ≤ 1400
  omega

theorem enter (h : Heap (stateBytes m p) p.extent) {want k : Nat}
    (found : requestedOrder (requestWord m p) = some want)
    (lo : want ≤ k) (hi : k ≤ h.top)
    (absent : ∀ i, want ≤ i → i < k → packed p m (headField i) = noBlock) :
    Walk p .entry m (early want k) (.scan h.top want k) m := by
  have top := Nat.le_trans lo hi
  obtain ⟨min,_,fits,_⟩ := request_some found
  exact .cons (.beginSizing h (Nat.le_trans fits (block_le_block.mpr top)))
    ((sizeWalk h found top (Nat.le_refl _) min).append (scanWalk h lo hi absent))

theorem accept (h : Heap (stateBytes m p) p.extent) {want k offset : Nat}
    (pick : select (stateBytes m p) (blockBytes h.top) (requestWord m p) = some (want,k,offset)) :
    Walk p .entry m (chosenRoute h.start want k offset (packed p m (h.start+offset+8)))
      .returned (outputBytes m p) := by
  let next := packed p m (h.start+offset+8)
  obtain ⟨req,lo,hi,bound,head,present⟩ := selection_bounds pick
  have min := (request_some req).1
  have selected := selected_free h bound (head ▸ present)
  rw [← head] at selected
  obtain ⟨block,first⟩ := selected
  have successor : next ≠ noBlock → ⟨next,k,true⟩ ∈ h.blocks :=
    fun ne => (next_free h first ne).1
  have front := enter h req lo hi (selection_minimal pick)
  let ws := takeWrites h.start k next ++ allSplitWrites h.start offset want k
  have take : Walk p (.scan h.top want k) m [.unlink h.start k offset next]
      (.splitting h.start offset want k) (commit p m (takeWrites h.start k next)) :=
    .cons (.unlink h bound head.symm present block rfl successor) .nil
  have splits := splitWalk h block bound min lo (Nat.le_refl k) (commit p m (takeWrites h.start k next))
  have start := (front.append take).append splits
  rw [← commit_append] at start
  have count : packed p (commit p m ws) heapUsedField = packed p m heapUsedField := by
    rw [packed,commit,relocate_writes]
    exact read_preserved_below _ _ _ _ (early_writes_above_used h k offset next want)
  have align := h.startAligned
  obtain ⟨al,fit⟩ := offset_free_bounds h block
  have tail : Walk p (.splitting h.start offset want want) (commit p m ws)
      [.allocate (h.start+offset),.finish] .returned (outputBytes m p) := by
    refine .cons (.allocate (by omega) h.containsHeap.1 (by omega) fit count) (.cons .finish ?_)
    have resultEq : expected m p = ⟨h.start+offset+16,
        ws ++ allocationWrites (h.start+offset) want (packed p m heapUsedField)⟩ := by
      unfold expected result
      rw [h.size,pick]
      simp only [h.startWord]
      rfl
    have post := relocated_output h
    rw [resultEq] at post
    change (Write.mk p.payload.toNat 8 (h.start+offset+16)).apply
      (commit p m (ws ++ allocationWrites (h.start+offset) want (packed p m heapUsedField))) = _ at post
    rw [commit_append] at post
    rw [post]
    exact .nil
  exact start.append tail

theorem noPayload (h : Heap (stateBytes m p) p.extent)
    (absent : select (stateBytes m p) (blockBytes h.top) (requestWord m p) = none) :
    Walk p .empty m [.clear,.finish] .returned (outputBytes m p) := by
  have val : expected m p = ⟨0,[]⟩ := by
    unfold expected result
    rw [h.size,absent]
  have post := relocated_output h
  rw [val] at post
  rw [← post]
  exact .cons .clear (.cons .finish .nil)

theorem route_valid (h : Heap (stateBytes m p) p.extent) :
    Walk p .entry m (route m p) .returned (outputBytes m p) ∧ budget (route m p) ≤ 1400 := by
  have size : (publicKey m p).heapSize = blockBytes h.top := h.size
  have req : (publicKey m p).request = requestWord m p := rfl
  have base : (publicKey m p).heapStart = h.start := h.startWord
  unfold route decision
  rw [size,req,packed,h.size]
  by_cases large : blockBytes h.top < requestWord m p + 16
  · rw [if_pos large]
    exact ⟨.cons (.oversize h rfl large) (noPayload h (requestedOrder_oversize large _)),by decide⟩
  rw [if_neg large]
  have max := h.maximum
  cases pick : select (stateBytes m p) (blockBytes h.top) (requestWord m p) with
  | none =>
    obtain ⟨want,hi,wanted⟩ := request_exists _ _ h.minimum max (Nat.le_of_not_gt large)
    simp only [wanted,Option.getD_some,blockBytes,Nat.log2_two_pow]
    have empty := selection_none_heads wanted max pick
    have front := enter h wanted hi (Nat.le_refl _) (fun i lo lt => empty i lo (by omega))
    have header := h.containsHeap
    refine ⟨front.append (.cons (.exhausted (by omega) max (empty _ hi (Nat.le_refl _)))
      (noPayload h pick)),?_⟩
    rw [budget_append,early_budget]
    change 8 + ((want-6)*5 + 5 + (h.top-want)*8) + 10 ≤ 1400
    omega
  | some choice =>
    obtain ⟨want,k,offset⟩ := choice
    have next : (publicKey m p).selectedNext = some (packed p m (h.start+offset+8)) := by
      simp only [publicKey,h.size,pick,Option.map_some,h.startWord,packed]
    simp only [base,next,Option.getD_some]
    have facts := selection_bounds pick
    exact ⟨accept h pick,success_budget _ _ _ _ _ (request_some facts.1).1 facts.2.1 facts.2.2.2.1⟩

end Quic.HeapAlloc.Registered
