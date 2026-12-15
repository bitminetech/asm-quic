import Proofs.QuicHeapAllocEncoding

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {w : Write} {j : Nat}

def unlink (start order : Nat) (next : Option Nat) : List Write :=
  ⟨headField order,8,link next⟩ ::
    (if link next = noBlock then [] else [⟨start + link next + 16,8,noBlock⟩])

def announce (start base j : Nat) : List Write :=
  [⟨start+(base+blockBytes j),4,j⟩,⟨start+(base+blockBytes j)+4,4,1⟩,
   ⟨start+(base+blockBytes j)+8,8,noBlock⟩,⟨start+(base+blockBytes j)+16,8,noBlock⟩,
   ⟨headField j,8,base+blockBytes j⟩]

def mark (start base want count : Nat) : List Write :=
  [⟨start+base,4,want⟩,⟨start+base+4,4,0⟩,⟨heapUsedField,8,count⟩]

def actions (h : Heap mem extent) (base want order : Nat) :=
  unlink h.start order (h.freeList order).tail.head? ++
    ((List.range (order-want)).map (· + want)).reverse.flatMap (announce h.start base) ++
    mark h.start base want (used (replacement base want order h.blocks))

theorem Choice.resultEq (ch : Choice h base want order)
    (ok : select mem (blockBytes h.top) n = some (want,order,base)) :
    result mem n = ⟨h.start+base+headerBytes,actions h base want order⟩ := by
  have e : (h.freeList order)[0]? = some base := by rw [ch.head];rfl
  have next := (h.links _ _ _ e).1
  have eq : (h.freeList order)[0+1]? = (h.freeList order).tail.head? := by
    cases h.freeList order with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  rw [eq] at next
  unfold result actions
  rw [h.size,ok,h.startWord,h.used,usedAfter ch.found]
  dsimp only
  rw [next];rfl

theorem actionMem (ch : Choice h base want order) :
    w ∈ actions h base want order ↔
      (w ∈ unlink h.start order (h.freeList order).tail.head? ∨
      ∃ j, want ≤ j ∧ j < order ∧ w ∈ announce h.start base j) ∨
      w ∈ mark h.start base want (used (replacement base want order h.blocks)) := by
  simp only [actions,List.mem_append,List.mem_flatMap,List.mem_reverse,List.mem_map,List.mem_range]
  have := ch.le
  apply or_congr_left
  apply or_congr_right
  constructor
  · rintro ⟨j,⟨k,hi,rfl⟩,mem⟩
    exact ⟨_,by omega,by omega,mem⟩
  · rintro ⟨j,lo,hi,mem⟩
    exact ⟨j,⟨j-want,by omega,by omega⟩,mem⟩

theorem memberUpper (ch : Choice h base want order) (lo : want ≤ j) (lt : j < order) :
    upper base j ∈ replacement base want order h.blocks :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (pieces_mem.mpr
    ⟨j,lo,by have := ch.le;omega,rfl⟩))

theorem singleton (_ch : Choice h base want order) (lo : want ≤ j) (lt : j < order) :
    updated h base want order j = [base+blockBytes j] := by
  rw [updated,if_neg (by omega),if_pos ⟨lo,lt⟩]

theorem atOrder (h : Heap mem extent) (base want order : Nat) :
    updated h base want order order = (h.freeList order).tail := by simp [updated]

theorem noSentinel (h : Heap mem extent) {p j : Nat} (hit : p ∈ h.freeList j) : p < noBlock := by
  have fit := (h.headers _ ((h.listed j).2.2 p hit)).2.2.2.1
  change p + blockBytes j ≤ blockBytes h.top at fit
  have := block_max h.maximum
  unfold noBlock;omega

end Quic.HeapAlloc.Carve
