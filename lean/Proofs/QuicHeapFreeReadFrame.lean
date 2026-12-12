import Proofs.QuicHeapFreeBuddy
import Proofs.QuicHeapFreeLinks

namespace Quic.HeapFree

open Quic.HeapAlloc

def WriteApart (w : Write) (base width : Nat) : Prop :=
  w.offset + w.width ≤ base ∨ base + width ≤ w.offset

def applyWrites (ws : List Write) (mem : Bytes) : Bytes :=
  ws.foldl (fun m w => w.apply m) mem

theorem read_unchanged (ws : List Write) (mem : Bytes) (base width : Nat)
    (apart : ∀ w ∈ ws, WriteApart w base width) :
    readLE (applyWrites ws mem) base width = readLE mem base width := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  apply writes_frame
  intro w member
  rcases apart w member with h | h <;> omega

theorem blocks_apart {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b c : Block} (bIn : b ∈ heap.blocks) (cIn : c ∈ heap.blocks) (different : b ≠ c) :
    b.offset + blockBytes b.order ≤ c.offset ∨ c.offset + blockBytes c.order ≤ b.offset := by
  have apartAt (p : Nat) (first : b.covers p) (second : c.covers p) : False := by
    have endFits := (originalAligned heap bIn).fits
    have inside : p < blockBytes heap.top := Nat.lt_of_lt_of_le first.2 endFits
    obtain ⟨d, _, _, unique⟩ := heap.complete p inside
    exact different ((unique b bIn first).trans (unique c cIn second).symm)
  by_cases bc : b.offset ≤ c.offset
  · apply Or.inl
    by_cases h : b.offset + blockBytes b.order ≤ c.offset
    · exact h
    · exact False.elim (apartAt c.offset ⟨bc, Nat.lt_of_not_ge h⟩
        ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (blockBytes_pos _)⟩)
  · apply Or.inr
    by_cases h : c.offset + blockBytes c.order ≤ b.offset
    · exact h
    · exact False.elim (apartAt b.offset
        ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (blockBytes_pos _)⟩
        ⟨Nat.le_of_lt (Nat.lt_of_not_ge bc), Nat.lt_of_not_ge h⟩)

inductive UnlinkLocation (start k offset : Nat) (xs : List Nat) (w : Write) : Prop where
  | head (atHead : w.offset = headField k) (width : w.width = 8)
  | next (p : Nat) (member : p ∈ xs) (atNext : w.offset = start + p + 8) (width : w.width = 8)
  | prev (n : Nat) (member : n ∈ xs) (atPrev : w.offset = start + n + 16) (width : w.width = 8)
  | flag (atFlag : w.offset = start + offset + 4) (width : w.width = 4)

theorem unlink_location {start k offset : Nat} {xs : List Nat} {w : Write}
    (written : w ∈ unlink start k xs offset) :
    UnlinkLocation start k offset xs w := by
  rcases hp : (neighbors xs offset).1 with _ | prev <;>
    rcases hn : (neighbors xs offset).2 with _ | next <;>
    simp only [unlink, hp, hn, Option.elim, Option.toList, List.map_nil, List.map_cons,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at written
  · rcases written with rfl | rfl
    · exact .head rfl rfl
    · exact .flag rfl rfl
  · rcases written with rfl | rfl | rfl
    · exact .head rfl rfl
    · exact .prev _ (neighbors_next hn) rfl rfl
    · exact .flag rfl rfl
  · rcases written with rfl | rfl
    · exact .next _ (neighbors_prev hp) rfl rfl
    · exact .flag rfl rfl
  · rcases written with rfl | rfl | rfl
    · exact .next _ (neighbors_prev hp) rfl rfl
    · exact .prev _ (neighbors_next hn) rfl rfl
    · exact .flag rfl rfl


theorem unlink_header_apart {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b : Block} (bIn : b ∈ heap.blocks)
    {removed k : Nat} (removedIn : ⟨removed, k, true⟩ ∈ heap.blocks)
    (different : b.offset ≠ removed) {w : Write}
    (written : w ∈ unlink heap.start k (heap.freeList k) removed) :
    WriteApart w (heap.start + b.offset) 8 := by
  unfold WriteApart
  cases unlink_location written with
  | head atHead width =>
    have order := (heap.headers _ removedIn).2.1
    change k ≤ heap.top at order
    have head := head_fits (show k < 64 from Nat.lt_of_le_of_lt order heap.maximum)
    have low := heap.containsHeap.1
    omega
  | next p member atNext width =>
    let other : Block := ⟨p, k, true⟩
    have othIn : other ∈ heap.blocks := (heap.listed k).2.2 p member
    by_cases eq : b = other
    · rw [eq]
      exact Or.inr (by change heap.start + p + 8 ≤ w.offset; omega)
    · have ap := blocks_apart heap bIn othIn eq
      have sizeB := block_min (heap.headers _ bIn).1
      have sizeP := block_min (heap.headers _ othIn).1
      change b.offset + blockBytes b.order ≤ p ∨ p + blockBytes k ≤ b.offset at ap
      change 64 ≤ blockBytes k at sizeP
      omega
  | prev n member atPrev width =>
    let other : Block := ⟨n, k, true⟩
    have othIn : other ∈ heap.blocks := (heap.listed k).2.2 n member
    by_cases eq : b = other
    · rw [eq]
      exact Or.inr (by change heap.start + n + 8 ≤ w.offset; omega)
    · have ap := blocks_apart heap bIn othIn eq
      have sizeB := block_min (heap.headers _ bIn).1
      have sizeN := block_min (heap.headers _ othIn).1
      change b.offset + blockBytes b.order ≤ n ∨ n + blockBytes k ≤ b.offset at ap
      change 64 ≤ blockBytes k at sizeN
      omega
  | flag atFlag width =>
    have ne : b ≠ ⟨removed, k, true⟩ := fun eq => different (congrArg Block.offset eq)
    have ap := blocks_apart heap bIn removedIn ne
    have sizeB := block_min (heap.headers _ bIn).1
    have sizeR := block_min (heap.headers _ removedIn).1
    change b.offset + blockBytes b.order ≤ removed ∨ removed + blockBytes k ≤ b.offset at ap
    change 64 ≤ blockBytes k at sizeR
    omega

theorem unlink_links_apart {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b : Block} (bIn : b ∈ heap.blocks)
    {removed k : Nat} (removedIn : ⟨removed, k, true⟩ ∈ heap.blocks)
    (different : b.order ≠ k) {w : Write}
    (written : w ∈ unlink heap.start k (heap.freeList k) removed) :
    WriteApart w (heap.start + b.offset + 8) 16 := by
  unfold WriteApart
  have sizeB := block_min (heap.headers _ bIn).1
  have heapBefore {p : Nat} (member : ⟨p, k, true⟩ ∈ heap.blocks) :
      b.offset + 24 ≤ p ∨ p + 24 ≤ b.offset := by
    have ne : b ≠ ⟨p, k, true⟩ := fun eq => different (congrArg Block.order eq)
    have ap := blocks_apart heap bIn member ne
    change b.offset + blockBytes b.order ≤ p ∨ p + blockBytes k ≤ b.offset at ap
    have sizeP : 64 ≤ blockBytes k := block_min (heap.headers _ member).1
    omega
  cases unlink_location written with
  | head atHead width =>
    have order := (heap.headers _ removedIn).2.1
    change k ≤ heap.top at order
    have head := head_fits (show k < 64 from Nat.lt_of_le_of_lt order heap.maximum)
    have low := heap.containsHeap.1
    omega
  | next p member atNext width =>
    have ap := heapBefore ((heap.listed k).2.2 p member)
    omega
  | prev n member atPrev width =>
    have ap := heapBefore ((heap.listed k).2.2 n member)
    omega
  | flag atFlag width =>
    have ap := heapBefore removedIn
    omega

theorem unlink_head_apart {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {order k removed : Nat} (orderBound : order < 64) (different : order ≠ k)
    {w : Write} (written : w ∈ unlink heap.start k (heap.freeList k) removed) :
    WriteApart w (headField order) 8 := by
  unfold WriteApart
  have fit := head_fits orderBound
  have lower := heap.containsHeap.1
  cases unlink_location written with
  | head atHead width => unfold headField at *; omega
  | next p member atNext width => omega
  | prev n member atPrev width => omega
  | flag atFlag width => omega

end Quic.HeapFree
