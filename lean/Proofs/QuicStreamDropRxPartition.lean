import Proofs.QuicHeapFreeBuddy

namespace Quic.StreamDropRx

open Quic.HeapAlloc
open Quic.HeapFree

/-- A buddy partition independent of its encoded links and counters. -/
structure Partition (top : Nat) (blocks : List Block) : Prop where
  nodup : blocks.Nodup
  aligned : ∀ b ∈ blocks, minimumOrder ≤ b.order ∧ AlignedBlock b.offset b.order top
  complete : ∀ off < blockBytes top, ∃ b, b ∈ blocks ∧ b.covers off ∧
    ∀ c ∈ blocks, c.covers off → c = b

theorem Heap.partition {m : Bytes} {n : Nat} (h : Heap m n) :
    Partition h.top h.blocks :=
  ⟨h.uniqueBlock, fun b hb => ⟨(h.headers b hb).1, originalAligned h hb⟩, h.complete⟩

theorem merge_covers {off order pos : Nat} (aligned : blockBytes order ∣ off) :
    (⟨min off (buddyOffset off order), order + 1, true⟩ : Block).covers pos ↔
      (⟨off, order, true⟩ : Block).covers pos ∨
        (⟨buddyOffset off order, order, true⟩ : Block).covers pos := by
  obtain ⟨_, halves⟩ := buddy_pair aligned
  simp only [Block.covers, block_double, Nat.mul_two]
  rcases halves with ⟨first, second⟩ | ⟨first, second⟩ <;> omega

theorem Partition.replace {top : Nat} {bs : List Block} {off order : Nat}
    {free : Bool} (h : Partition top bs)
    (anchor : (⟨off, order, free⟩ : Block) ∈ bs)
    (buddy : (⟨buddyOffset off order, order, true⟩ : Block) ∈ bs)
    (low : order < top) :
    Partition top (⟨min off (buddyOffset off order), order + 1, true⟩ ::
      (bs.erase ⟨off, order, free⟩).erase ⟨buddyOffset off order, order, true⟩) := by
  let a : Block := ⟨off, order, free⟩
  let b : Block := ⟨buddyOffset off order, order, true⟩
  let c : Block := ⟨min off (buddyOffset off order), order + 1, true⟩
  let rem := (bs.erase a).erase b
  have geom := h.aligned a anchor
  have cover (i : Nat) : c.covers i ↔ a.covers i ∨ b.covers i :=
    merge_covers geom.2.aligned
  have remMem (x : Block) : x ∈ rem ↔ x ≠ a ∧ x ≠ b ∧ x ∈ bs := by
    simp only [rem, List.Nodup.mem_erase_iff (List.Nodup.erase _ h.nodup),
      List.Nodup.mem_erase_iff h.nodup]
    exact ⟨fun ⟨l, r, m⟩ => ⟨r, l, m⟩, fun ⟨l, r, m⟩ => ⟨r, l, m⟩⟩
  have cNot : c ∉ rem := by
    intro hc
    have old := (remMem c).mp hc
    have ca : a.covers off :=
      ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (blockBytes_pos order)⟩
    have cc := (cover off).mpr (Or.inl ca)
    have fit : off + blockBytes order ≤ blockBytes top := geom.2.fits
    have pos := blockBytes_pos order
    obtain ⟨d, _, _, uniq⟩ := h.complete off (by omega)
    exact old.1 ((uniq c old.2.2 cc).trans (uniq a anchor ca).symm)
  have newGeometry := (buddy_aligned geom.2 low).1
  refine ⟨List.nodup_cons.mpr ⟨cNot, List.Nodup.erase _ (List.Nodup.erase _ h.nodup)⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨Nat.le_trans geom.1 (Nat.le_succ order), newGeometry⟩
    · exact h.aligned x ((remMem x).mp rest).2.2
  · intro i inside
    obtain ⟨d, hd, dc, uniq⟩ := h.complete i inside
    by_cases first : d = a ∨ d = b
    · have cc : c.covers i := (cover i).mpr (first.elim (fun e => Or.inl (e ▸ dc))
        (fun e => Or.inr (e ▸ dc)))
      refine ⟨c, List.mem_cons_self, cc, ?_⟩
      intro x hx xc
      rcases List.mem_cons.mp hx with rfl | rest
      · rfl
      · have old := (remMem x).mp rest
        have eq := uniq x old.2.2 xc
        exact False.elim (first.elim (fun e => old.1 (eq.trans e)) (fun e => old.2.1 (eq.trans e)))
    · refine ⟨d, List.mem_cons_of_mem _ ((remMem d).mpr ⟨fun e => first (.inl e),
        fun e => first (.inr e), hd⟩), dc, ?_⟩
      intro x hx xc
      rcases List.mem_cons.mp hx with rfl | rest
      · exact False.elim <| ((cover i).mp xc).elim
          (fun ac => first (.inl (uniq a anchor ac).symm))
          (fun bc => first (.inr (uniq b buddy bc).symm))
      · exact uniq x ((remMem x).mp rest).2.2 xc

theorem Partition.mark {top : Nat} {bs : List Block} (h : Partition top bs)
    {a : Block} (member : a ∈ bs) :
    Partition top ({ a with free := true } :: bs.erase a) := by
  let b := { a with free := true }
  have same (i : Nat) : b.covers i ↔ a.covers i := Iff.rfl
  have distinct : b ∉ bs.erase a := by
    intro hb
    obtain ⟨diff, found⟩ := (List.Nodup.mem_erase_iff h.nodup).mp hb
    have fit := (h.aligned a member).2.fits
    have pos := blockBytes_pos a.order
    obtain ⟨d, _, _, uniq⟩ := h.complete a.offset (by omega)
    have ac : a.covers a.offset := ⟨Nat.le_refl _, by omega⟩
    exact diff ((uniq b found ((same _).mpr ac)).trans (uniq a member ac).symm)
  refine ⟨List.nodup_cons.mpr ⟨distinct, List.Nodup.erase _ h.nodup⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | other
    · exact h.aligned a member
    · exact h.aligned x (List.mem_of_mem_erase other)
  · intro i hi
    obtain ⟨d, hd, dc, uniq⟩ := h.complete i hi
    by_cases eq : d = a
    · subst d
      refine ⟨b, List.mem_cons_self, (same i).mpr dc, ?_⟩
      intro x hx xc
      rcases List.mem_cons.mp hx with rfl | other
      · rfl
      · obtain ⟨diff, found⟩ := (List.Nodup.mem_erase_iff h.nodup).mp other
        exact False.elim (diff (uniq x found xc))
    · have retained := (List.Nodup.mem_erase_iff h.nodup).mpr ⟨eq, hd⟩
      refine ⟨d, List.mem_cons_of_mem _ retained, dc, ?_⟩
      intro x hx xc
      rcases List.mem_cons.mp hx with rfl | other
      · exact False.elim (eq (uniq a member ((same i).mp xc)).symm)
      · exact uniq x (List.mem_of_mem_erase other) xc

def Merge.block (merge : Merge) : Block := ⟨merge.removed, merge.order, true⟩

def Release.remaining (release : Release) (blocks : List Block) : List Block :=
  release.merges.foldl (fun bs merge => bs.erase (Merge.block merge)) blocks

def Release.root (release : Release) : Block := ⟨release.offset, release.order, true⟩

theorem coalesce_partition {m : Bytes} {n : Nat} (heap : Heap m n) (fuel : Nat)
    {bs : List Block} (hp : Partition heap.top bs) (active : Block) (present : active ∈ bs)
    (room : active.order + fuel ≤ heap.top)
    (hasBuddy : ∀ b ∈ heap.blocks, b.free = true → active.order ≤ b.order → b ∈ bs) :
    let r := coalesce heap fuel active.offset active.order
    Partition heap.top (Release.root r :: Release.remaining r (bs.erase active)) := by
  induction fuel generalizing active bs with
  | zero =>
    exact hp.mark present
  | succ f ih =>
    let offset := active.offset
    let order := active.order
    let buddy : Block := ⟨buddyOffset offset order, order, true⟩
    by_cases inHeap : buddy ∈ heap.blocks
    · have inPart := hasBuddy buddy inHeap rfl (Nat.le_refl _)
      have lower : order < heap.top := by change order + (f + 1) ≤ heap.top at room; omega
      let parent : Block := ⟨min offset buddy.offset, order + 1, true⟩
      let survivors := (bs.erase active).erase buddy
      let next := parent :: survivors
      have merged : Partition heap.top next := by
        cases active
        exact hp.replace present inPart lower
      have available (b : Block) (old : b ∈ heap.blocks) (free : b.free = true)
          (orderGe : parent.order ≤ b.order) : b ∈ next := by
        apply List.mem_cons_of_mem
        apply (List.Nodup.mem_erase_iff (List.Nodup.erase _ hp.nodup)).mpr
        have hi : order + 1 ≤ b.order := orderGe
        have bNe : b ≠ buddy := by intro eq; subst b; change order + 1 ≤ order at hi; omega
        have activeNe : b ≠ active := by intro eq; subst b; change order + 1 ≤ order at hi; omega
        exact ⟨bNe, (List.Nodup.mem_erase_iff hp.nodup).mpr
          ⟨activeNe, hasBuddy b old free (show order ≤ b.order by omega)⟩⟩
      have parentRoom : parent.order + f ≤ heap.top := by
        change order + 1 + f ≤ heap.top
        change order + (f + 1) ≤ heap.top at room
        omega
      have tail := ih merged parent List.mem_cons_self parentRoom available
      simp only [coalesce, List.contains_eq_mem, show
        (⟨buddyOffset active.offset active.order, active.order, true⟩ : Block) ∈
          heap.blocks from inHeap]
      have removeParent : next.erase parent = survivors := by simp [next]
      rw [removeParent] at tail
      exact tail
    · simp only [coalesce, List.contains_eq_mem, show
        ¬ (⟨buddyOffset active.offset active.order, active.order, true⟩ : Block) ∈
          heap.blocks from inHeap]
      exact hp.mark present

end Quic.StreamDropRx
