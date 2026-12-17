import Proofs.QuicStreamFreeTotal

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

open Quic.StreamDropRx (released releasedList released_mem heapAfterRelease)

structure Shape where
  start : Nat
  top : Nat
  blocks : Block → Prop
  lists : Nat → List Nat

def shape {m : Bytes} {n : Nat} (h : Heap m n) : Shape :=
  ⟨h.start, h.top, (· ∈ h.blocks), h.freeList⟩

theorem header_unique {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {a b : Block} (ma : a ∈ heap.blocks) (mb : b ∈ heap.blocks)
    (same : a.offset = b.offset) : a = b := by
  have fit := (heap.headers a ma).2.2.2.1
  have pos := blockBytes_pos a.order
  obtain ⟨_, _, _, unique⟩ := heap.complete a.offset (by omega)
  exact (unique a ma ⟨Nat.le_refl _, by omega⟩).trans
    (unique b mb ⟨by omega, by have pos := blockBytes_pos b.order; omega⟩).symm

theorem coalesce_topology {m m' : Bytes} {n n' : Nat} (h : Heap m n) (h' : Heap m' n')
    (same : ∀ b, b ∈ h.blocks ↔ b ∈ h'.blocks) (fuel offset order : Nat) :
    coalesce h fuel offset order = coalesce h' fuel offset order := by
  induction fuel generalizing offset order with
  | zero => rfl
  | succ fuel ih =>
    simp only [coalesce, List.contains_eq_mem, same, ih]

structure Topology {m m' : Bytes} {n : Nat} (h : Heap m n) (h' : Heap m' n) : Prop where
  start : h.start = h'.start
  top : h.top = h'.top
  blocks : ∀ b, b ∈ h.blocks ↔ b ∈ h'.blocks
  lists : h.freeList = h'.freeList

theorem Topology.anchor {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b b' : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b') : b = b' := by
  obtain ⟨mem, _, ptr⟩ := allocatedBlock_spec pick
  obtain ⟨mem', _, ptr'⟩ := allocatedBlock_spec pick'
  have offEq : b.offset = b'.offset := by
    rw [← same.start] at ptr'
    unfold Quic.HeapFree.payloadOffset at ptr ptr'
    omega
  exact header_unique h mem ((same.blocks b').mpr mem') offEq

theorem Topology.release {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b) :
    Topology (heapAfterRelease h pick) (heapAfterRelease h' pick') := by
  let r := coalesce h (h.top - b.order) b.offset b.order
  let r' := coalesce h' (h'.top - b.order) b.offset b.order
  have runs : r = r' := by
    unfold r r'
    rw [same.top]
    exact coalesce_topology h h' same.blocks _ _ _
  refine ⟨same.start, same.top, ?_, ?_⟩
  · intro a
    change a ∈ released r b h.blocks ↔ a ∈ released r' b h'.blocks
    rw [← runs, released_mem h.uniqueBlock, released_mem h'.uniqueBlock, same.blocks]
  · change releasedList r h.freeList = releasedList r' h'.freeList
    rw [runs, same.lists]


theorem same_shape {h : Heap m n} {k : Heap out n} :
    shape h = shape k ↔ Topology h k := by
  simp only [shape, Shape.mk.injEq]
  constructor
  · rintro ⟨first, top, blocks, lists⟩
    exact ⟨first, top, fun b => Iff.of_eq (congrFun blocks b), lists⟩
  · intro eq
    exact ⟨eq.start, eq.top, funext fun b => propext (eq.blocks b), eq.lists⟩

/-- A release changes the public partition and the ordered free lists.
    The resulting shape is independent of all payload bytes and of the
    enumeration order chosen by the partition witness. -/
def Advances (n : Nat) (s : Shape) (off : Nat) (t : Shape) : Prop :=
  ∃ (mem : Bytes) (h : Heap mem n) (b : Block) (pick : allocatedBlock h off = some b),
    shape h = s ∧ shape (heapAfterRelease h pick) = t

noncomputable def advance (n : Nat) (s : Shape) (off : Nat) : Shape := by
  classical
  exact if step : ∃ t, Advances n s off t then Classical.choose step else s

theorem advance_eq {h : Heap m n} {b : Block} {off : Nat}
    (pick : allocatedBlock h off = some b) :
    advance n (shape h) off = shape (heapAfterRelease h pick) := by
  have step : ∃ t, Advances n (shape h) off t := ⟨_, m, h, b, pick, rfl, rfl⟩
  unfold advance
  rw [dif_pos step]
  obtain ⟨actual, k, c, found, eq, next⟩ := Classical.choose_spec step
  have same := same_shape.mp eq
  have anchor := same.anchor found pick
  subst c
  exact next.symm.trans (same_shape.mpr (same.release found pick))

end Quic.StreamFree
