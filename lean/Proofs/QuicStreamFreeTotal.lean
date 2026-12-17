import Proofs.QuicStreamFreeFinish

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

variable {heap : Heap m n} {tx rx : List Nat}

/-- The two traversals can use the current heap at every call. The input
    supplies disjoint live blocks, not a prescribed coalescence schedule. -/
theorem complete (d : Directory l m heap.start)
    {mid last : Bytes} {ws rs : List Write}
    (send : StreamDrop.Releases n l.stream m tx ws mid)
    (sendFit : ∀ w ∈ ws, w.offset + w.width ≤ n)
    (k : Heap mid n) (startEq : k.start = heap.start) (topEq : k.top = heap.top)
    (allocated : ∀ p, (∃ b, allocatedBlock k p = some b) ↔
      p ∉ tx ∧ ∃ b, allocatedBlock heap p = some b)
    (receive : StreamDropRx.Releases n l.stream mid rx rs last)
    (receiveFit : ∀ w ∈ rs, w.offset + w.width ≤ n)
    (receiveOwn : StreamDrop.Ownership k last rx) :
    Result l n m tx rx (finish l last) ∧ Survives l m (finish l last) ∧
      StreamDrop.Ownership heap (finish l last) (tx ++ rx) := by
  obtain ⟨u, us, ut, live⟩ := receiveOwn
  obtain ⟨middle, g1⟩ := d.send heap.startWord send
  obtain ⟨before, g2⟩ := middle.receive (k.startWord.trans startEq) receive
  have final := before.survives
  have ends := (us.trans startEq)
  have onHeap : Directory l last u.start := ends.symm ▸ before
  refine ⟨⟨ws, mid, rs, last, send, receive, ?_, rfl⟩,
    { final with generation := final.generation.trans (g2.trans g1) },
    heapAfterFinish u onHeap, ends, ut.trans topEq, ?_⟩
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have fits : heap.start ≤ n := by have := heap.containsHeap; omega
    rcases hw with (h | h) | rfl | rfl
    · exact sendFit _ h
    · exact receiveFit _ h
    · exact Nat.le_trans before.edits.1.2 fits
    · exact Nat.le_trans before.edits.2.2 fits
  · intro p
    change (∃ b, allocatedBlock u p = some b) ↔ _
    rw [live, allocated]
    simp only [List.mem_append, not_or, and_assoc, and_left_comm]

theorem total (h : Input l heap tx rx) :
    ∃ out, Result l n m tx rx out ∧ Survives l m out ∧ StreamDrop.Ownership heap out (tx ++ rx) := by
  have receiver : StreamDrop.Receiver heap l.stream rx (StreamDrop.receiveDone m l.stream) :=
    ⟨h.directory.slot, h.receive, rfl⟩
  obtain ⟨ws, mid, send, fit, k, rem, first, top, transfer⟩ :=
    StreamDrop.send_all receiver h.send h.separate
  obtain ⟨rs, last, result⟩ := StreamDropRx.release_all k rem.slot rem.chain
  exact ⟨finish l last, complete h.directory send fit k first top transfer result.contents
    result.capacity result.allocator⟩

end Quic.StreamFree
