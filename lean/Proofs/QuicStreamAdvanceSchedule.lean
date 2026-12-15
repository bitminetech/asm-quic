import Proofs.QuicStreamAdvanceVisible

namespace Quic.StreamAdvance
open Quic.HeapAlloc Quic.HeapFree Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree heapAfterRelease release_preserves_stream release_preserves_other_block)

variable {m u : Bytes} {n s p : Nat} {h : Heap m n} {q : List Nat}

def retirePrefix (ack base : Nat) : List Nat → List Nat → List Nat
  | off::rest, len::sizes =>
    if base+len ≤ ack then off :: retirePrefix ack (base+len) rest sizes else []
  | _,_ => []

theorem Queue.remaining (a : Queue h s (p::q)) {b : Block}
    (pick : allocatedBlock ((unlink_edit s p m q).heap h a.slot) p = some b) :
    let out := after ((unlink_edit s p m q).heap h a.slot) p
    q.map (chunkSize out) = q.map (chunkSize m) ∧ readLE out (baseField s) 8 = boundary s m p ∧
    frontier s out = frontier s m ∧ finSeen s out = finSeen s m ∧
    readLE out (writtenField s) 8 = readLE m (writtenField s) 8 := by
  let e := unlink_edit s p m q
  let k := e.heap h a.slot
  have slot : StreamSlot k s := e.slot a.slot
  obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp a.chain.distinct
  have original (off : Nat) (om : off ∈ q) : ∃ other, allocatedBlock k off = some other :=
    a.chain.allocated off (List.mem_cons_of_mem _ om)
  have different (off : Nat) (om : off ∈ q) : off ≠ p := by
    intro eq
    exact fresh (eq ▸ om)
  have same (off : Nat) (om : off ∈ q) : chunkSize (after k p) off = chunkSize m off := by
    obtain ⟨other, hit⟩ := original off om
    obtain ⟨mem,live,addr⟩ := allocatedBlock_spec hit
    have ne : other ≠ b := by
      intro eq
      subst other
      exact different off om (addr.trans (allocatedBlock_spec pick).2.2.symm)
    have size := block_min (k.headers _ mem).1
    unfold payloadOffset headerBytes at addr
    unfold chunkSize
    rw [release_preserves_other_block k pick mem live ne _ _ (by omega)]
    exact e.payload a.slot (a.chain.allocated off (List.mem_cons_of_mem _ om)) 8
  have preserve (i : Nat) (lo : s+96 ≤ i) (hi : i+8 ≤ s+streamBytes) :
      readLE (after k p) i 8 = readLE m i 8 := by
    rw [release_preserves_stream k slot pick (by omega)]
    apply readLE_agree
    intro j hj
    simp only [unlink,clearTail,detach,advanceBase,baseField,StreamAdvance.headField,tailField]
    split <;> simp only [Write.apply] <;> repeat' first | rw [if_neg (by omega)] | rfl
  refine ⟨List.map_congr_left same,?_,?_,?_,preserve _ (by unfold writtenField;omega)
    (by unfold writtenField streamBytes;omega)⟩
  · change readLE (after k p) _ 8 = _
    rw [release_preserves_stream k slot pick (by unfold baseField streamBytes;omega),unlink_base a]
  · change frontier s (after k p) = _
    rw [frontier,wordLE,preserve _ (by unfold frontierField;omega) (by unfold frontierField streamBytes;omega)]
    rfl
  · change finSeen s (after k p) = _
    rw [finSeen,wordLE,preserve _ (by unfold ranges;omega) (by unfold ranges streamBytes;omega)]
    rfl

theorem Path.public {k : Heap u n} {released : List Nat} (a : Path n s h q released k) :
    released = retirePrefix (frontier s m).toNat (readLE m (baseField s) 8) q (q.map (chunkSize m)) ∧
    frontier s u = frontier s m ∧ finSeen s u = finSeen s m ∧
    readLE u (writtenField s) 8 = readLE m (writtenField s) 8 := by
  induction a with
  | @stop m h q a blocked =>
    refine ⟨?_,rfl,rfl,rfl⟩
    cases q with
    | nil => rfl
    | cons off rest =>
      have cmp := Nat.not_le_of_lt (blocked off rest rfl)
      unfold boundary at cmp
      rw [List.map_cons,retirePrefix,if_neg cmp]
  | @step m u h p rest released b k a done pick tail ih =>
    obtain ⟨sizes,base,ack,fin,written⟩ := a.remaining pick
    obtain ⟨taken,ack',fin',written'⟩ := ih
    rw [ack,base,sizes] at taken
    refine ⟨?_,ack'.trans ack,fin'.trans fin,written'.trans written⟩
    unfold boundary at done
    rw [List.map_cons,retirePrefix,if_pos done,taken]
    rfl

end Quic.StreamAdvance
