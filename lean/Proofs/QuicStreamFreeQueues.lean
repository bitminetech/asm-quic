import Proofs.QuicStreamFreePlan
import Proofs.QuicStreamDropTraversal

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

set_option maxHeartbeats 1250000

variable {h : Heap m n} {tx rx : List Nat}

theorem send_plan (slot : StreamDrop.StreamSlot h l.stream)
    (q : StreamDrop.Chain h l.stream tx) :
    ∃ ws mid, StreamDrop.Releases n l.stream m tx ws mid ∧
      (∀ w ∈ ws, w.offset + w.width ≤ n) ∧
      Plan l n start (.loop false) m (pops n false (shape h) tx) (.loop true) mid ∧
      ∃ k : Heap mid n, StreamDrop.Traversal n l.stream h tx k ∧
        update n (shape h) tx = shape k := by
  induction tx generalizing m with
  | nil =>
    exact ⟨[], m, .empty m, by simp, .cons (.empty q.head) (.nil _ _), h, .nil, rfl⟩
  | cons off rest ih =>
    let d := StreamDrop.heapAfterDetach h slot rest
    obtain ⟨b, pick⟩ := q.allocated off List.mem_cons_self
    have own : allocatedBlock d off = some b := pick
    let next := StreamDrop.heapAfterRelease d own
    have nextSlot := StreamDrop.releasedSlot d (StreamDrop.detachedSlot h slot rest) own
    obtain ⟨ws, mid, release, fit, path, k, tr, shapeEq⟩ :=
      ih nextSlot (StreamDrop.releasedTail h slot q own)
    have step : advance n (shape h) off = shape next := advance_eq own
    obtain ⟨head, link⟩ := StreamDrop.chain_cons_head q
    have room := StreamDrop.chain_payload_bounds q List.mem_cons_self
    refine ⟨StreamDrop.detach l.stream rest :: (writes d off ++ ws), mid,
      .cons d ⟨b, own⟩ release, ?_, ?_, k, .cons slot own tr, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | heapWrite | remaining
      · have := (StreamDrop.head_bounds slot).2.1
        have := h.containsHeap.2
        change StreamDrop.headField l.stream + 8 ≤ n
        omega
      · exact writes_fit d w heapWrite
      · exact fit w remaining
    · rw [pops, step]
      exact .cons (.pop (l := l) (m := m) (rx := false) (off := off) (rest := rest) head link room d ⟨b, own⟩) path
    · unfold update
      rw [List.foldl_cons, step]
      exact shapeEq

theorem receive_plan (slot : StreamDrop.StreamSlot h l.stream)
    (q : StreamDropRx.Chain h l.stream rx) :
    ∃ ws last, StreamDropRx.Releases n l.stream m rx ws last ∧
      (∀ w ∈ ws, w.offset + w.width ≤ n) ∧
      Plan l n start (.loop true) m (pops n true (shape h) rx) .index last ∧
      StreamDrop.Ownership h last rx := by
  induction rx generalizing m with
  | nil =>
    exact ⟨[], m, .empty m, by simp, .cons (.empty q.head) (.nil _ _),
      h, rfl, rfl, fun _ => by simp⟩
  | cons off rest ih =>
    let d := StreamDropRx.heapAfterDetach h slot rest
    obtain ⟨b, pick⟩ := q.allocated off List.mem_cons_self
    have own : allocatedBlock d off = some b := pick
    let next := StreamDropRx.heapAfterRelease d own
    have nextSlot := StreamDropRx.releasedSlot d (StreamDropRx.detachedSlot h slot rest) own
    obtain ⟨ws, last, release, fit, path, k, first, top, same⟩ :=
      ih nextSlot (StreamDropRx.releasedTail h slot q own)
    have step : advance n (shape h) off = shape next := advance_eq own
    obtain ⟨head, link⟩ := StreamDropRx.chain_cons_head q
    have room := StreamDropRx.chain_payload_bounds q List.mem_cons_self
    refine ⟨StreamDropRx.detach l.stream rest :: (writes d off ++ ws), last,
      .cons d ⟨b, own⟩ release, ?_, ?_, k, first, top, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | heapWrite | remaining
      · have := (StreamDropRx.head_bounds slot).2.1
        have := h.containsHeap.2
        change StreamDropRx.headField l.stream + 8 ≤ n
        omega
      · exact writes_fit d w heapWrite
      · exact fit w remaining
    · rw [pops, step]
      exact .cons (.pop (l := l) (m := m) (rx := true) (off := off) (rest := rest) head link room d ⟨b, own⟩) path
    · intro p
      rw [same, StreamDropRx.released_allocation d own]
      change (p ∉ rest ∧ p ≠ off ∧ ∃ b, allocatedBlock h p = some b) ↔ _
      simp only [List.mem_cons, not_or, and_assoc, and_left_comm]

end Quic.StreamFree
