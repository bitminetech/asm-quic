import Reference.QuicStreamResetLocal
import Proofs.QuicStreamDropJoint

namespace Quic.StreamResetLocal
open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (StreamSlot Field heapAfterField field_read field_slot viewHeap
  viewSlot viewChain view_read write_other read_write_eq receiveDone flagsField)

variable {m actual : Bytes} {n stream : Nat} {tx rx : List Nat} {h : Heap m n}

theorem code_field (stream code : Nat) : Field stream (recordCode stream code) := by
  simp [Field,recordCode,codeField,StreamDropRx.streamBytes]

theorem flags_field (m : Bytes) (stream : Nat) : Field stream (recordFlags m stream) := by
  simp [Field,recordFlags,flagsField,StreamDropRx.streamBytes]

theorem flags_unchanged (m : Bytes) (stream code : Nat) :
    flags ((recordCode stream code).apply m) stream = flags m stream := by
  unfold flags
  rw [write_other m _ _ _ (Or.inr (by simp [flagsField,recordCode,codeField]))]

theorem done_bit (f : BitVec 64) : (resetFlags f).getLsbD 8 = true := by
  unfold resetFlags
  split <;> simp_all

theorem completed (m : Bytes) (stream code : Nat) : receiveDone (updated m stream code) stream = true := by
  have eq := read_write_eq ((recordCode stream code).apply m) (recordFlags m stream)
  have small : (resetFlags (flags m stream)).toNat < 256^8 := (resetFlags (flags m stream)).isLt
  change readLE (updated m stream code) (flagsField stream) 8 =
    (resetFlags (flags m stream)).toNat % 256^8 at eq
  unfold receiveDone
  rw [eq,Nat.mod_eq_of_lt small,BitVec.ofNat_toNat]
  exact done_bit _

structure Queues (h : Heap m n) (stream : Nat) (tx rx : List Nat) : Prop where
  slot : StreamSlot h stream
  send : StreamDrop.Chain h stream tx
  pending : StreamDropRx.Chain h stream rx

theorem Queues.store (q : Queues h stream tx rx) {w : Write} (ok : Field stream w)
    (left : WriteApart w (StreamDrop.headField stream) 8)
    (right : WriteApart w (StreamDropRx.headField stream) 8) :
    Queues (heapAfterField h q.slot ok) stream tx rx := by
  refine ⟨field_slot q.slot ok,⟨q.send.distinct,?_,?_,q.send.allocated⟩,
    ⟨q.pending.distinct,?_,?_,q.pending.allocated⟩⟩
  · exact (write_other m w _ _ left).trans q.send.head
  · intro i off hit
    obtain ⟨b,found⟩ := q.send.allocated off (List.mem_of_getElem? hit)
    have pos := (allocatedBlock_spec found).2.2
    unfold payloadOffset at pos
    rw [field_read q.slot ok (off + StreamDrop.nextOffset) 8 (Or.inr (by omega))]
    exact q.send.links i off hit
  · exact (write_other m w _ _ right).trans q.pending.head
  · intro i off hit
    obtain ⟨b,found⟩ := q.pending.allocated off (List.mem_of_getElem? hit)
    have pos := (allocatedBlock_spec found).2.2
    unfold payloadOffset at pos
    rw [field_read q.slot ok (off + StreamDropRx.nextOffset) 8 (Or.inr (by omega))]
    exact q.pending.links i off hit

theorem Queues.code (q : Queues h stream tx rx) (value : Nat) :
    Queues (heapAfterField h q.slot (code_field stream value)) stream tx rx :=
  q.store (code_field stream value) (Or.inl (by simp [recordCode,codeField,StreamDrop.headField]))
    (Or.inl (by simp [recordCode,codeField,StreamDropRx.headField]))

def newHeap (q : Queues h stream tx rx) (value : Nat) : Heap (updated m stream value) n :=
  heapAfterField _ (q.code value).slot (flags_field m stream)

theorem Queues.reset (q : Queues h stream tx rx) (value : Nat) :
    Queues (newHeap q value) stream tx rx :=
  (q.code value).store (flags_field m stream)
    (Or.inl (by simp [recordFlags,flagsField,StreamDrop.headField]))
    (Or.inl (by simp [recordFlags,flagsField,StreamDropRx.headField]))

end Quic.StreamResetLocal
