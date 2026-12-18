import Proofs.QuicOnResetStreamUpdate

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (StreamSlot Chain write_other streamTableField streamCountField)
open Quic.OnStopSending (Same)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {m mem buf : Bytes} {n stream : Nat} {h : Heap m n} {rx : List Nat}
variable {b : Buffers} {p : Profile} {r : Resources b m}

def DataWrite (h : Heap m n) (w : Write) :=
  fixedBytes ≤ w.offset ∧ w.offset + w.width ≤ h.start

theorem dataRead {w : Write} (ok : DataWrite h w) (a width : Nat)
    (sep : a + width ≤ fixedBytes ∨ h.start ≤ a) :
    readLE (w.apply m) a width = readLE m a width := by
  apply write_other
  unfold DataWrite at ok
  unfold WriteApart
  omega

def heapAfterData {m : Bytes} {n : Nat} (h : Heap m n)
    {wrt : Write} (ok : DataWrite h wrt) :
    Heap ((wrt).apply m) n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (dataRead ok 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (dataRead ok heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (dataRead ok heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers b member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers b member
    rw [dataRead ok (h.start + b.offset) 4 (Or.inr (by omega)),
      dataRead ok (h.start + b.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (dataRead ok heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (dataRead ok (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [dataRead ok (h.start + off + 8) 8 (Or.inr (by omega)),
      dataRead ok (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found

def Retained (h : Heap m n) (stream : Nat) (rx : List Nat) (buf : Bytes) :=
  ∃ d : Heap buf n, Same h d ∧ StreamSlot d stream ∧ Chain d stream rx

theorem Retained.store (q : Retained h stream rx buf) (w : Write)
    (bounds : DataWrite h w)
    (live : WriteApart w (stream + 4) 4)
    (head : WriteApart w (StreamDropRx.headField stream) 8) :
    Retained h stream rx (w.apply buf) := by
  obtain ⟨d,same,slot,chain⟩ := q
  have ok : DataWrite d w := ⟨bounds.1,by rw [same.start]; exact bounds.2⟩
  refine ⟨heapAfterData d ok,⟨same.start,same.top,same.blocks,same.freeList⟩,
    ⟨?_,slot.outsideFixed,slot.beforeHeap,slot.aligned,(write_other _ _ _ _ live).trans slot.live⟩,
    ⟨chain.distinct,(write_other _ _ _ _ head).trans chain.head,?_,chain.allocated⟩⟩
  · rw [dataRead ok streamTableField 8 (Or.inl (by decide)),
      dataRead ok streamCountField 8 (Or.inl (by decide))]
    exact slot.index
  · intro i off hit
    obtain ⟨block,found⟩ := chain.allocated off (List.mem_of_getElem? hit)
    have pos := (allocatedBlock_spec found).2.2
    unfold payloadOffset at pos
    rw [dataRead ok (off + StreamDropRx.nextOffset) 8 (Or.inr (by omega))]
    exact chain.links i off hit

theorem changeQueues (o : Owned r) (nz : (resolved r).offset ≠ 0) :
    Retained o.heap (resolved r).offset o.rx
      (update (resolved r) (conn r) r.errorCode r.size) := by
  obtain ⟨d,same,ready⟩ := o.resolve
  obtain ⟨slot,chain,_⟩ := ready nz
  have q : Retained o.heap (resolved r).offset o.rx (resolved r).arena := ⟨d,same,slot,chain⟩
  have sep := (connectionBounds r nz).1
  have high := slot.beforeHeap
  rw [same.start] at high
  unfold StreamDropRx.streamBytes at high
  have low := slot.outsideFixed
  have owner : fixedBytes ≤ conn r := by
    simp only [conn,fixedBytes,StreamFree.Layout.conn,ConnAt.slotOffset,ConnAt.tableOffset]
    omega
  unfold update credited
  dsimp only
  apply Retained.store
  apply Retained.store
  apply Retained.store
  apply Retained.store
  apply Retained.store
  apply Retained.store
  apply Retained.store q
  all_goals
    simp only [DataWrite,WriteApart,StreamDropRx.headField,StreamDrop.flagsField,
      RxLimits.streamSeenOffset,RxLimits.connectionSeenOffset,RxLimits.streamFinalOffset]
    omega

theorem outputValue (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (word : wordAt mem (b.output+8) = BitVec.ofNat 64 (resolved r).offset) :
    StreamDropRx.Registered.offsetWord mem (b.drop p) = (resolved r).offset := by
  have bounds := selected_bounds r nz
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.state
  have h := congrArg BitVec.toNat word
  unfold wordAt at h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (resolved r).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show readLE mem (b.output+8).toNat 8 < 2^64 from StreamDrop.readLE_bound _ _ _)] at h
  exact h

end Quic.OnResetStream.Registered
