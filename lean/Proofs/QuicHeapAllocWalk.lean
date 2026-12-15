import Proofs.QuicHeapAllocOutput
import Proofs.QuicHeapAllocPublic
import Proofs.QuicHeapAllocRegion

namespace Quic.HeapAlloc.Registered

open Quic.Baseline

attribute [local irreducible] readLE select
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem request_exists (n top : Nat) (minimum : minimumOrder ≤ top) (max : top < 64)
    (fits : n + 16 ≤ blockBytes top) : ∃ want ≤ top, requestedOrder n = some want := by
  have req : requestedOrder n ≠ none := by
    intro absent
    have no := List.find?_eq_none.mp absent top (mem_orders.mpr ⟨minimum, max⟩)
    exact no (decide_eq_true fits)
  cases pick : requestedOrder n with
  | none => contradiction
  | some want =>
    refine ⟨want, ?_, rfl⟩
    by_cases above : want ≤ top
    · exact above
    exfalso
    have short := (request_some pick).2.2.2 top minimum (by omega)
    exact (Nat.not_lt_of_ge fits) short

def splitList (want current : Nat) : List Nat :=
  ((List.range (current - want)).map (· + want)).reverse

theorem split_list_step {want current : Nat} (less : want < current) :
    splitList want current = (current-1) :: splitList want (current-1) := by
  unfold splitList
  rw [show current-want = (current-1-want)+1 by omega, List.range_succ, List.map_append,
    List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, show current - 1 - want + want = current - 1 by omega]

def splitWrites (start offset k : Nat) : List Write :=
  let upper := offset + blockBytes k
  [⟨start + upper, 4, k⟩, ⟨start + upper + 4, 4, 1⟩,
   ⟨start + upper + 8, 8, noBlock⟩, ⟨start + upper + 16, 8, noBlock⟩,
   ⟨headField k, 8, upper⟩]

theorem shift_block {k : Nat} (positive : 0 < k) (bound : k < 64) :
    BitVec.ofNat 64 (blockBytes k) >>> (1 : Nat) = BitVec.ofNat 64 (blockBytes (k-1)) := by
  apply BitVec.eq_of_toNat_eq
  have smallK : blockBytes k < 2^64 := by have h := block_max bound; omega
  have smallJ : blockBytes (k-1) < 2^64 := by
    have h := block_max (show k-1 < 64 by omega)
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt smallK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallJ]
  have twice := block_double (k-1)
  rw [show k-1+1 = k by omega] at twice
  rw [twice]
  omega

def takeWrites (start k next : Nat) : List Write :=
  ⟨headField k, 8, next⟩ ::
    (if next = noBlock then [] else [⟨start + next + 16, 8, noBlock⟩])

def allocationWrites (block order used : Nat) : List Write :=
  [⟨block, 4, order⟩, ⟨block + 4, 4, 0⟩, ⟨960, 8, used + blockBytes order⟩]


def allSplitWrites (start offset want current : Nat) : List Write :=
  (splitList want current).flatMap (splitWrites start offset)

def commit (p : Buffers) (m : Bytes) (ws : List Write) : Bytes :=
  (ws.map (relocate p)).foldl (fun b w => w.apply b) m

theorem commit_append (p : Buffers) (m : Bytes) (xs ys : List Write) :
    commit p m (xs ++ ys) = commit p (commit p m xs) ys := by
  simp [commit,List.foldl_append]

theorem early_writes_above_used {mem : Bytes} {extent : Nat}
    (heap : Heap mem extent) (order offset next want : Nat) :
    ∀ w ∈ takeWrites heap.start order next ++ allSplitWrites heap.start offset want order,
      960 + 8 ≤ w.offset := by
  have bound := heap.containsHeap.1
  unfold fixedBytes at bound
  intro w memW
  rw [List.mem_append] at memW
  rcases memW with h | h
  · unfold takeWrites at h
    simp only [List.mem_cons] at h
    rcases h with rfl | tail
    · change 968 ≤ 968 + order * 8
      omega
    · split at tail
      · exact False.elim (List.not_mem_nil tail)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        subst w
        change 968 ≤ heap.start + next + 16
        omega
  · unfold allSplitWrites at h
    obtain ⟨k, _, has⟩ := List.mem_flatMap.mp h
    simp only [splitWrites, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl | rfl | rfl | rfl <;> dsimp only [headField] <;> omega


/-- Phases record the live allocator operands at the boundaries shared by
    the two instruction schedules. Addresses are offsets until the machine
    proofs add the state or heap base. -/
inductive Phase where
  | entry
  | sizing (request top k : Nat)
  | scan (top want k : Nat)
  | splitting (start offset want k : Nat)
  | empty
  | publish (value : Nat)
  | returned

/-- Each segment determines a list of fetch and data events in each ISA.
    Payload contents and the used-byte counter never occur in this index. -/
inductive Segment where
  | guard | initialize | grow | seek | skip (k : Nat) | exhausted (k : Nat)
  | unlink (start k offset next : Nat)
  | divide (start offset k : Nat)
  | allocate (block : Nat)
  | clear | finish

def Segment.limit : Segment → Nat
  | .guard => 5 | .initialize => 8 | .grow => 5 | .seek => 5
  | .skip _ => 8 | .exhausted _ => 6 | .unlink .. => 14
  | .divide .. => 14 | .allocate _ => 10 | .clear => 1 | .finish => 3

def budget (ss : List Segment) := (ss.map Segment.limit).sum

def packed (p : Buffers) (m : Bytes) (off : Nat) := readLE (stateBytes m p) off 8

inductive Leg (p : Buffers) : Phase → Bytes → Segment → Phase → Bytes → Prop where
  | oversize {m : Bytes} {top : Nat}
      (heap : Heap (stateBytes m p) p.extent) (eq : heap.top = top)
      (large : blockBytes top < requestWord m p + 16) :
      Leg p .entry m .guard .empty m
  | beginSizing {m : Bytes} (heap : Heap (stateBytes m p) p.extent)
      (fits : requestWord m p + 16 ≤ blockBytes heap.top) :
      Leg p .entry m .initialize (.sizing (requestWord m p) heap.top 6) m
  | grow {m : Bytes} {top request k : Nat}
      (small : blockBytes k < request + 16) (fit : request+16 ≤ blockBytes top)
      (bound : top < 64) :
      Leg p (.sizing request top k) m .grow (.sizing request top (k+1)) m
  | seek {m : Bytes} {top request k : Nat}
      (enough : request+16 ≤ blockBytes k) (bound : k < 64) :
      Leg p (.sizing request top k) m .seek (.scan top k k) m
  | skip {m : Bytes} {top want k : Nat}
      (fits : fixedBytes ≤ p.extent) (below : k < top) (bound : top < 64)
      (absent : packed p m (headField k) = noBlock) :
      Leg p (.scan top want k) m (.skip k) (.scan top want (k+1)) m
  | exhausted {m : Bytes} {top want : Nat}
      (fits : fixedBytes ≤ p.extent) (bound : top < 64)
      (absent : packed p m (headField top) = noBlock) :
      Leg p (.scan top want top) m (.exhausted top) .empty m
  | unlink {m : Bytes} {want k offset next : Nat} (heap : Heap (stateBytes m p) p.extent)
      (bound : k < 64) (head : packed p m (headField k) = offset) (present : offset ≠ noBlock)
      (block : ⟨offset,k,true⟩ ∈ heap.blocks)
      (read : packed p m (heap.start + offset + 8) = next)
      (succ : next ≠ noBlock → ⟨next,k,true⟩ ∈ heap.blocks) :
      Leg p (.scan heap.top want k) m (.unlink heap.start k offset next)
        (.splitting heap.start offset want k) (commit p m (takeWrites heap.start k next))
  | divide {m : Bytes} {start offset want k : Nat}
      (bound : k+1 < 64) (lower : want ≤ k)
      (aligned : (start + offset + blockBytes k) % 8 = 0)
      (fits : start + offset + blockBytes k + 24 ≤ p.extent) (header : fixedBytes ≤ p.extent) :
      Leg p (.splitting start offset want (k+1)) m (.divide start offset k)
        (.splitting start offset want k) (commit p m (splitWrites start offset k))
  | allocate {m : Bytes} {start offset want used : Nat}
      (bound : want < 64) (header : fixedBytes ≤ start)
      (aligned : (start + offset) % 8 = 0) (fits : start + offset + 24 ≤ p.extent)
      (value : packed p m heapUsedField = used) :
      Leg p (.splitting start offset want want) m (.allocate (start + offset))
        (.publish (start+offset+16)) (commit p m (allocationWrites (start+offset) want used))
  | clear {m : Bytes} : Leg p .empty m .clear (.publish 0) m
  | finish {m : Bytes} {v : Nat} :
      Leg p (.publish v) m .finish .returned ((Write.mk p.payload.toNat 8 v).apply m)

inductive Walk (p : Buffers) : Phase → Bytes → List Segment → Phase → Bytes → Prop where
  | nil {a m} : Walk p a m [] a m
  | cons {a m b u c v k ks} : Leg p a m k b u → Walk p b u ks c v → Walk p a m (k::ks) c v

variable {p : Buffers} {m : Bytes}

theorem Walk.append {a b c u v ks ts} (h : Walk p a m ks b u) (t : Walk p b u ts c v) :
    Walk p a m (ks ++ ts) c v := by
  induction h with
  | nil => exact t
  | cons h _ ih => exact .cons h (ih t)

def sizeRoute (k want : Nat) := List.replicate (want-k) Segment.grow ++ [.seek]
def scanRoute (want k : Nat) := (List.range' want (k-want)).map Segment.skip
def splitRoute (start offset want k : Nat) := (splitList want k).map (Segment.divide start offset)

theorem sizeWalk (heap : Heap (stateBytes m p) p.extent) {want k : Nat}
    (request : requestedOrder (requestWord m p) = some want) (hi : want ≤ heap.top)
    (lo : minimumOrder ≤ k) (le : k ≤ want) :
    Walk p (.sizing (requestWord m p) heap.top k) m (sizeRoute k want)
      (.scan heap.top want want) m := by
  obtain ⟨_,bound,fits,small⟩ := request_some request
  induction distance : want-k generalizing k with
  | zero =>
    have eq : k = want := by omega
    subst k
    simp [sizeRoute]
    exact .cons (.seek fits bound) .nil
  | succ n ih =>
    have lt : k < want := by omega
    unfold sizeRoute
    rw [distance,List.replicate_succ,List.cons_append]
    refine .cons (.grow (small k lo lt) (Nat.le_trans fits (block_le_block.mpr hi)) heap.maximum) ?_
    have tail := ih (k := k+1) (by omega) (by omega) (by omega)
    simpa only [sizeRoute,show want-(k+1) = n by omega] using tail

theorem scanWalk (heap : Heap (stateBytes m p) p.extent) {want j k : Nat}
    (lo : j ≤ k) (hi : k ≤ heap.top)
    (empty : ∀ i, j ≤ i → i < k → packed p m (headField i) = noBlock) :
    Walk p (.scan heap.top want j) m (scanRoute j k) (.scan heap.top want k) m := by
  induction distance : k-j generalizing j with
  | zero =>
    have eq : j = k := by omega
    subst j
    simp [scanRoute]; exact .nil
  | succ n ih =>
    have fit := heap.containsHeap
    unfold scanRoute
    rw [distance,List.range'_succ,List.map_cons]
    refine .cons (.skip (by omega) (by omega) heap.maximum (empty j (by omega) (by omega))) ?_
    have tail := ih (j := j+1) (by omega) (fun i ge => empty i (by omega)) (by omega)
    simpa only [scanRoute,show k-(j+1) = n by omega] using tail

theorem splitWalk (heap : Heap (stateBytes m p) p.extent) {want k offset j : Nat}
    (block : ⟨offset,k,true⟩ ∈ heap.blocks) (bound : k < 64) (min : minimumOrder ≤ want)
    (lo : want ≤ j) (hi : j ≤ k) (u : Bytes) :
    Walk p (.splitting heap.start offset want j) u (splitRoute heap.start offset want j)
      (.splitting heap.start offset want want) (commit p u (allSplitWrites heap.start offset want j)) := by
  induction distance : j-want generalizing j u with
  | zero =>
    have eq : j = want := by omega
    subst j
    simp [splitRoute,splitList,allSplitWrites,commit]; exact .nil
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨al,fit⟩ := split_fits heap block (j := j) (by omega) (by omega)
      have header := heap.containsHeap
      unfold splitRoute allSplitWrites
      rw [split_list_step (by omega), List.map_cons,List.flatMap_cons,commit_append]
      exact .cons (.divide (by omega) (by omega) al fit (by omega))
        (ih (j := j) (by omega) (by omega) _ (by omega))

end Quic.HeapAlloc.Registered
