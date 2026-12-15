import Proofs.QuicHeapAllocWords

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {w x : Write} {start : Nat} {lists : Nat → List Nat}

inductive Interior (start : Nat) (lists : Nat → List Nat) (b : Block) : Write → Prop
  | level : Interior start lists b ⟨start + b.offset,4,b.order⟩
  | flag : Interior start lists b ⟨start + b.offset + 4,4,if b.free then 1 else 0⟩
  | next (i : Nat) (found : (lists b.order)[i]? = some b.offset) (free : b.free = true) :
      Interior start lists b ⟨start + b.offset + 8,8,link (lists b.order)[i+1]?⟩
  | prev (i : Nat) (found : (lists b.order)[i]? = some b.offset) (free : b.free = true) :
      Interior start lists b ⟨start + b.offset + 16,8,link (if i = 0 then none else (lists b.order)[i-1]?)⟩

inductive Fixed (extent start top : Nat) (bs : List Block) (lists : Nat → List Nat) : Write → Prop
  | size : Fixed extent start top bs lists ⟨0,8,extent⟩
  | heap : Fixed extent start top bs lists ⟨heapOffsetField,8,start⟩
  | len : Fixed extent start top bs lists ⟨heapSizeField,8,blockBytes top⟩
  | bytes : Fixed extent start top bs lists ⟨heapUsedField,8,used bs⟩
  | head (k : Nat) (hi : k < 64) : Fixed extent start top bs lists ⟨headField k,8,link (lists k).head?⟩

def Field (extent start top : Nat) (bs : List Block) (lists : Nat → List Nat) (w : Write) :=
  Fixed extent start top bs lists w ∨ ∃ b ∈ bs, Interior start lists b w

theorem uniqueIndex {xs : List Nat} (nd : xs.Nodup) {i j v : Nat}
    (hi : xs[i]? = some v) (hj : xs[j]? = some v) : i = j := by
  have lt : i < xs.length := by
    by_cases h : i < xs.length
    · exact h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hi;cases hi
  exact List.getElem?_inj lt nd (hi.trans hj.symm)

theorem Interior.compatible (a : Interior start lists b w) (d : Interior start lists b x)
    (nd : (lists b.order).Nodup) : apart w x ∨ w = x := by
  cases a <;> cases d <;> simp only [apart]
  all_goals first | right;trivial | right;rfl | left;omega | skip
  all_goals
    rename_i i hi _ j hj _
    rw [uniqueIndex nd hi hj]
    exact .inr rfl

theorem Fixed.compatible (a : Fixed extent start top bs lists w)
    (d : Fixed extent start top bs lists x) : apart w x ∨ w = x := by
  cases a <;> cases d <;> simp only [apart,heapOffsetField,heapSizeField,heapUsedField,headField]
  all_goals first | right;trivial | right;rfl | left;omega | skip
  rename_i i hi j hj
  by_cases eq : i = j
  · subst i;right;rfl
  left;omega

theorem Fixed.bound (a : Fixed extent start top bs lists w) : w.offset+w.width ≤ fixedBytes := by
  cases a <;> simp only [heapOffsetField,heapSizeField,heapUsedField,headField,fixedBytes] <;> omega

theorem Interior.bound (a : Interior start lists b w) (p : Sized top b) :
    start+b.offset ≤ w.offset ∧ w.offset+w.width ≤ start+b.offset+blockBytes b.order := by
  have := block_min p.1
  cases a <;> simp only <;> omega

theorem compatible (p : Partition top bs) (nd : ∀ j, (lists j).Nodup) (room : fixedBytes ≤ start)
    (a : Field extent start top bs lists w) (d : Field extent start top bs lists x) :
    apart w x ∨ w = x := by
  rcases a with a|⟨b,hb,inside⟩ <;> rcases d with d|⟨c,hc,other⟩
  · exact a.compatible d
  · have := other.bound (p.sized _ hc)
    have := a.bound
    unfold apart;omega
  · have := inside.bound (p.sized _ hb)
    have := d.bound
    unfold apart;omega
  · by_cases eq : b = c
    · subst c;exact inside.compatible other (nd _)
    have perm := p.permute (List.perm_cons_erase hb)
    have diff := (List.pairwise_cons.mp perm.disjoint).1 c ((List.mem_erase_of_ne (Ne.symm eq)).mpr hc)
    have := inside.bound (p.sized _ hb)
    have := other.bound (p.sized _ hc)
    unfold Apart at diff
    unfold apart;omega

end Quic.HeapAlloc.Carve
