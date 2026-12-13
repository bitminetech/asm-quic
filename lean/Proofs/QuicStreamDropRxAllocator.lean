import Proofs.QuicStreamDropRxReleaseFrame
import Proofs.QuicStreamDropRxTopology

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

def allocatedBytes (blocks : List Block) : Nat :=
  (blocks.filterMap fun b => if b.free then none else some (blockBytes b.order)).sum

theorem allocatedBytes_cons (b : Block) (bs : List Block) :
    allocatedBytes (b :: bs) = (if b.free then 0 else blockBytes b.order) + allocatedBytes bs := by
  cases eq : b.free <;> simp [allocatedBytes, eq]

theorem allocatedBytes_erase {b : Block} {bs : List Block} (hb : b ∈ bs) :
    allocatedBytes (bs.erase b) + (if b.free then 0 else blockBytes b.order) = allocatedBytes bs := by
  induction bs with
  | nil => simp at hb
  | cons head tail ih =>
    by_cases eq : head = b
    · subst head
      rw [List.erase_cons_head, allocatedBytes_cons]
      omega
    · have other := (List.mem_cons.mp hb).resolve_left (Ne.symm eq)
      have different : (head == b) = false := by simpa using eq
      rw [List.erase_cons, if_neg (by simpa using different), allocatedBytes_cons, allocatedBytes_cons]
      have count := ih other
      omega

theorem allocatedBytes_remove_free {b : Block} {bs : List Block} (free : b.free = true) :
    allocatedBytes (bs.erase b) = allocatedBytes bs := by
  by_cases mem : b ∈ bs
  · simpa [free] using allocatedBytes_erase mem
  · rw [List.erase_of_not_mem mem]

theorem allocatedBytes_merges (ms : List Merge) (bs : List Block) :
    allocatedBytes (ms.foldl (fun bs m => bs.erase (Merge.block m)) bs) =
      allocatedBytes bs := by
  induction ms generalizing bs with
  | nil => rfl
  | cons m tail ih =>
    rw [List.foldl_cons, ih, allocatedBytes_remove_free (show (Merge.block m).free = true from rfl)]

theorem allocatedBytes_released {m : Bytes} {n : Nat} (h : Heap m n) {anchor : Block}
    (a : anchor ∈ h.blocks) (live : anchor.free = false) (r : Release) :
    allocatedBytes (released r anchor h.blocks) = readLE m heapUsedField 8 - blockBytes anchor.order := by
  have eq := allocatedBytes_erase a
  rw [live] at eq
  change allocatedBytes (h.blocks.erase anchor) + blockBytes anchor.order = allocatedBytes h.blocks at eq
  rw [released, allocatedBytes_cons, Release.remaining, allocatedBytes_merges]
  simp only [Release.root, if_true, Nat.zero_add]
  change allocatedBytes (h.blocks.erase anchor) = readLE m heapUsedField 8 - blockBytes anchor.order
  rw [h.used]
  change allocatedBytes (h.blocks.erase anchor) = allocatedBytes h.blocks - blockBytes anchor.order
  omega

theorem released_writes {m : Bytes} {n off : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    writes h off =
      ⟨heapUsedField, 8, readLE m heapUsedField 8 - blockBytes a.order⟩ ::
      (r.merges.flatMap fun merge => unlink h.start merge.order (h.freeList merge.order) merge.removed) ++
      push h.start (h.freeList r.order) r.offset r.order := by
  have nonzero := Nat.ne_of_gt (allocatedBlock_pos pick).1
  simp [writes, pick, nonzero]

theorem release_fixed_below {m : Bytes} {n off pos width : Nat} (h : Heap m n)
    (small : pos + width ≤ heapUsedField) :
    readLE (after h off) pos width = readLE m pos width := by
  by_cases zero : off = 0
  · simp [zero, zero_after]
  rcases pick : allocatedBlock h off with _ | anchor
  · simp [after, writes, zero, pick]
  apply read_unchanged
  intro w written
  rcases release_location h pick written with fixed | ⟨b, _, _, inside⟩
  · exact Or.inr (by omega)
  · have start := h.containsHeap.1
    have front : heapUsedField ≤ fixedBytes := by decide
    exact Or.inr (by unfold InBlock at inside; omega)

theorem released_used {m : Bytes} {n off : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) :
    readLE (after h off) heapUsedField 8 = readLE m heapUsedField 8 - blockBytes a.order := by
  let r := coalesce h (h.top - a.order) a.offset a.order
  let rest := (r.merges.flatMap fun merge => unlink h.start merge.order
    (h.freeList merge.order) merge.removed) ++ push h.start (h.freeList r.order) r.offset r.order
  let first : Write := ⟨heapUsedField, 8, readLE m heapUsedField 8 - blockBytes a.order⟩
  have eq : writes h off = [] ++ first :: rest := released_writes h pick
  change readLE (applyWrites (writes h off) m) heapUsedField 8 = _
  rw [eq]
  have after := read_after_last [] rest m first (by
    intro other hm
    have low := h.containsHeap.1
    apply Or.inr
    change heapUsedField + 8 ≤ other.offset
    rcases List.mem_append.mp hm with merge | pushed
    · obtain ⟨mv, _, found⟩ := List.mem_flatMap.mp merge
      cases unlink_location found with
      | head o w => rw [o]; unfold heapUsedField Quic.HeapAlloc.headField; omega
      | next p hp o w => rw [o]; unfold fixedBytes at low; unfold heapUsedField; omega
      | prev p hp o w => rw [o]; unfold fixedBytes at low; unfold heapUsedField; omega
      | flag o w => rw [o]; unfold fixedBytes at low; unfold heapUsedField; omega
    · rcases push_location pushed with ⟨o, _⟩ | tail | ⟨p, hp, o, _⟩
      · rw [o]; unfold heapUsedField Quic.HeapAlloc.headField; omega
      · unfold fixedBytes at low
        unfold heapUsedField
        omega
      · rw [o]; unfold fixedBytes at low; unfold heapUsedField; omega)
  change readLE (applyWrites ([] ++ first :: rest) m) heapUsedField 8 =
    (readLE m heapUsedField 8 - blockBytes a.order) % 256 ^ 8 at after
  rw [after, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (readLE_bound m heapUsedField 8))]

end Quic.StreamDropRx
