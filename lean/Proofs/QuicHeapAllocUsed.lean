import Proofs.QuicHeapAllocPartition

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

def used (bs : List Block) := (bs.filterMap fun b => if b.free then none else some (blockBytes b.order)).sum

theorem usedPerm {cs : List Block} (same : bs.Perm cs) : used bs = used cs := by
  have permSum {x y : List Nat} (p : x.Perm y) : x.sum = y.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap a b as => simp only [List.sum_cons];omega
    | trans _ _ ih jh => exact ih.trans jh
  exact permSum (same.filterMap (fun b => if b.free then none else some (blockBytes b.order)))

theorem leftmost (bs : List Block) (pos : bs ≠ []) :
    ∃ b ∈ bs, ∀ c ∈ bs, b.offset ≤ c.offset := by
  induction bs with
  | nil => contradiction
  | cons a as ih =>
    by_cases empty : as = []
    · subst as;exact ⟨a,by simp,by simp⟩
    obtain ⟨b,hb,le⟩ := ih empty
    by_cases first : a.offset ≤ b.offset
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact Nat.le_refl _
      exact Nat.le_trans first (le c hc)
    · refine ⟨b,List.mem_cons_of_mem a hb,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · omega
      exact le _ hc

theorem usedBound (fuel : Nat) {start : Nat} (small : bs.length ≤ fuel)
    (size : ∀ b ∈ bs, Sized top b) (sep : bs.Pairwise Apart)
    (after : ∀ b ∈ bs, start ≤ b.offset) (bound : start ≤ blockBytes top) :
    start + used bs ≤ blockBytes top := by
  induction fuel generalizing start bs with
  | zero =>
    have nil : bs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [nil];exact bound
  | succ fuel ih =>
    by_cases empty : bs = []
    · rw [empty];exact bound
    obtain ⟨a,ha,le⟩ := leftmost bs empty
    let rest := bs.erase a
    have perm : bs.Perm (a::rest) := List.perm_cons_erase ha
    have len := perm.length_eq
    rw [List.length_cons] at len
    have sub (c : Block) (hc : c ∈ rest) : c ∈ bs :=
      perm.mem_iff.mpr (List.mem_cons_of_mem _ hc)
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp ((perm.pairwise_iff (fun h => apart_symm h)).mp sep)
    have right (c : Block) (hc : c ∈ rest) : a.offset+blockBytes a.order ≤ c.offset := by
      have diff := apart c hc
      have := le c (sub _ hc)
      have := block_min (size c (sub _ hc)).1
      unfold Apart at diff
      omega
    have next := ih (bs := rest) (by omega) (fun c hc => size _ (sub _ hc)) tail right
      (size a ha).2.2.2
    have := after _ ha
    rw [usedPerm perm]
    cases e : a.free
    · have eq : used (a::rest) = blockBytes a.order + used rest := by simp [used,e]
      rw [eq];omega
    · have eq : used (a::rest) = used rest := by simp [used,e]
      rw [eq];omega

theorem usedPieces (base want n : Nat) (bs : List Block) : used (pieces base want n ++ bs) = used bs := by
  have empty : ((pieces base want n).filterMap fun b => if b.free then none else some (blockBytes b.order)) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pieces,List.range_succ,List.map_append,List.filterMap_append]
      unfold pieces at ih
      rw [ih]
      rfl
  rw [used,List.filterMap_append,empty,List.nil_append]
  rfl

theorem usedAfter (sel : source base order ∈ bs) :
    used (replacement base want order bs) = used bs + blockBytes want := by
  have prev := usedPerm (List.perm_cons_erase sel)
  have unchanged : used bs = used (bs.erase (source base order)) := prev
  unfold replacement
  rw [show ∀ xs, used (lower base want::xs) = blockBytes want + used xs from
    fun xs => by simp [used,lower],usedPieces,← unchanged,Nat.add_comm]

theorem usedFits (p : Partition top bs) (hi : top < 64) : used bs < 2^64 := by
  have := usedBound bs.length (start := 0) (Nat.le_refl _) p.sized p.disjoint
    (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
  have := block_max hi
  omega

end Quic.HeapAlloc.Carve
