import Proofs.QuicHeapAllocReference

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

def lower (p k : Nat) : Block := ⟨p,k,false⟩
def upper (p k : Nat) : Block := ⟨p+blockBytes k,k,true⟩
def source (p k : Nat) : Block := ⟨p,k,true⟩

def Sized (top : Nat) (b : Block) :=
  minimumOrder ≤ b.order ∧ b.order ≤ top ∧ b.offset % blockBytes b.order = 0 ∧
  b.offset + blockBytes b.order ≤ blockBytes top

def Apart (a b : Block) :=
  a.offset + blockBytes a.order ≤ b.offset ∨ b.offset + blockBytes b.order ≤ a.offset

structure Partition (top : Nat) (bs : List Block) : Prop where
  sized : ∀ b ∈ bs, Sized top b
  disjoint : bs.Pairwise Apart
  full : ∀ i < blockBytes top, ∃ b ∈ bs, b.covers i

theorem apart_symm : Apart b c → Apart c b := Or.symm

theorem separate (h : Heap mem extent) (hb : b ∈ h.blocks) (hc : c ∈ h.blocks)
    (diff : b ≠ c) : Apart b c := by
  have sb := h.headers _ hb
  have sc := h.headers _ hc
  have := block_min sb.1
  have := block_min sc.1
  have fit := sb.2.2.2.1
  have fits := sc.2.2.2.1
  apply Classical.byContradiction
  intro no
  unfold Apart at no
  obtain ⟨_,_,_,only⟩ := h.complete (max b.offset c.offset) (by omega)
  exact diff ((only b hb (by unfold Block.covers;omega)).trans
    (only c hc (by unfold Block.covers;omega)).symm)

theorem initial (h : Heap mem extent) : Partition h.top h.blocks := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain ⟨lo,hi,al,fit,_⟩ := h.headers _ hb
    exact ⟨lo,hi,al,fit⟩
  · exact h.uniqueBlock.imp_of_mem fun ha hb ne => separate h ha hb ne
  · intro i hi
    obtain ⟨a,ha,hit,_⟩ := h.complete i hi
    exact ⟨a,ha,hit⟩

theorem Partition.permute {cs : List Block} (p : Partition top bs) (eq : bs.Perm cs) :
    Partition top cs := by
  refine ⟨fun a ha => p.sized _ (eq.mem_iff.mpr ha),?_,?_⟩
  · exact (eq.pairwise_iff (fun h => apart_symm h)).mp p.disjoint
  · intro i hi
    obtain ⟨a,ha,x⟩ := p.full i hi
    exact ⟨a,eq.mem_iff.mp ha,x⟩

theorem Partition.take (p : Partition top (source base order :: bs)) :
    Partition top (lower base order :: bs) := by
  obtain ⟨apart,tail⟩ := List.pairwise_cons.mp p.disjoint
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun a ha => apart a ha,tail⟩,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact p.sized (source base order) List.mem_cons_self
    · exact p.sized _ (List.mem_cons_of_mem _ hx)
  · intro i hi
    obtain ⟨a,ha,x⟩ := p.full i hi
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨_,List.mem_cons_self,x⟩
    · exact ⟨_,List.mem_cons_of_mem _ ha,x⟩

theorem Partition.split (p : Partition top (lower base (order+1) :: bs))
    (lo : minimumOrder ≤ order) :
    Partition top (lower base order :: upper base order :: bs) := by
  have parent := p.sized _ List.mem_cons_self
  obtain ⟨apart,tail⟩ := List.pairwise_cons.mp p.disjoint
  simp only [Sized,lower,block_double] at parent
  have al : base % blockBytes order = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero parent.2.2.1))
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp only [Sized,lower];omega
    rcases List.mem_cons.mp ha with rfl|ha
    · refine ⟨lo,?_,?_,?_⟩
      · exact Nat.le_of_succ_le parent.2.1
      · change (base + blockBytes order) % blockBytes order = 0
        rw [Nat.add_mod_right,al]
      · simp only [upper];omega
    exact p.sized _ (List.mem_cons_of_mem _ ha)
  · simp only [List.pairwise_cons,List.forall_mem_cons]
    refine ⟨⟨.inl (Nat.le_refl _),?_⟩,?_,tail⟩
    all_goals
      intro a ha
      have e := apart a ha
      simp only [Apart,lower,upper,block_double] at e ⊢
      omega
  · intro i hi
    obtain ⟨a,ha,hit⟩ := p.full i hi
    rcases List.mem_cons.mp ha with rfl|ha
    · simp only [Block.covers,lower,block_double] at hit
      by_cases lt : i < base + blockBytes order
      · exact ⟨_,List.mem_cons_self,hit.1,lt⟩
      · refine ⟨upper base order,by simp,?_⟩
        simp only [Block.covers,upper];omega
    · exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),hit⟩

def pieces (base want count : Nat) :=
  (List.range count).map fun i => upper base (i + want)

theorem pieces_mem : b ∈ pieces base want n ↔
    ∃ i, want ≤ i ∧ i < want+n ∧ b = upper base i := by
  simp only [pieces,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩;exact ⟨j+want,by omega,by omega,rfl⟩
  · rintro ⟨j,lo,hi,rfl⟩
    exact ⟨j-want,by omega,by rw [Nat.sub_add_cancel lo]⟩

theorem Partition.divide (p : Partition top (lower base (want+n) :: bs))
    (lo : minimumOrder ≤ want) :
    Partition top (lower base want :: (pieces base want n ++ bs)) := by
  induction n generalizing bs with
  | zero => exact p
  | succ n ih =>
    rw [Nat.add_succ] at p
    have next := ih (p.split (by omega))
    simpa only [pieces,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,Nat.add_comm n want] using next

def replacement (base want order : Nat) (bs : List Block) :=
  lower base want :: (pieces base want (order-want) ++ bs.erase (source base order))

theorem replace (h : Heap mem extent) (found : source base order ∈ h.blocks)
    (lo : minimumOrder ≤ want) (le : want ≤ order) :
    Partition h.top (replacement base want order h.blocks) := by
  have old := ((initial h).permute (List.perm_cons_erase found)).take
  apply Partition.divide _ lo
  rw [Nat.add_sub_of_le le]
  exact old

theorem Partition.nodup (p : Partition top bs) : bs.Nodup := by
  refine p.disjoint.imp_of_mem ?_
  intro a b ha hb diff same
  subst b
  have := block_min (p.sized a ha).1
  unfold Apart at diff
  omega

theorem Partition.only (p : Partition top bs) (ha : b ∈ bs) (hb : c ∈ bs)
    {i : Nat} (one : b.covers i) (two : c.covers i) : b = c := by
  by_cases eq : b = c
  · exact eq
  have q := p.permute (List.perm_cons_erase ha)
  have mem : c ∈ bs.erase b := (List.mem_erase_of_ne (Ne.symm eq)).mpr hb
  have apart := (List.pairwise_cons.mp q.disjoint).1 c mem
  unfold Apart at apart
  unfold Block.covers at one two
  omega

end Quic.HeapAlloc.Carve
