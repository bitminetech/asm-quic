import Proofs.QuicConnFreePrefix

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamDropRx (read_write_eq write_other)
open Quic.StreamFree (heapAfterEdit)

variable {l : Layout} {f : Fields} {ss : List Member}

theorem finish_transfer (h : Heap m n) (b : StreamFree.Bounds l.base h.start) :
    ∃ k : Heap (finish l m) n, Transfer h k [] := by
  have bounds := Layout.bounds b
  have tls : fixedBytes ≤ l.tls ∧ l.tls + 8 ≤ h.start := by unfold Layout.tls; omega
  have sent : fixedBytes ≤ l.sent ∧ l.sent + 8 ≤ h.start := by unfold Layout.sent; omega
  have token : fixedBytes ≤ l.token ∧ l.token + 8 ≤ h.start := by unfold Layout.token; omega
  have used : fixedBytes ≤ l.used ∧ l.used + 4 ≤ h.start := by unfold Layout.used; omega
  let a := heapAfterEdit h (wrt := zero l.tls) tls
  let b := heapAfterEdit a (wrt := zero l.sent) sent
  let c := heapAfterEdit b (wrt := zero l.token) token
  exact ⟨_, (((Transfer.edit h (w := zero l.tls) tls).trans
    (Transfer.edit a (w := zero l.sent) sent)).trans (Transfer.edit b (w := zero l.token) token)).trans
      (Transfer.edit c (w := ⟨l.used, 4, 0⟩) used)⟩

theorem finish_words (l : Layout) (m : Bytes) :
    readLE (finish l m) l.used 4 = 0 ∧ readLE (finish l m) l.tls 8 = 0 ∧
    readLE (finish l m) l.sent 8 = 0 ∧ readLE (finish l m) l.token 8 = 0 ∧
    readLE (finish l m) l.conn 4 = readLE m l.conn 4 := by
  have clear (m : Bytes) (p w : Nat) : readLE ((Write.mk p w 0).apply m) p w = 0 :=
    (read_write_eq m ⟨p, w, 0⟩).trans (Nat.zero_mod _)
  unfold finish zero Layout.used Layout.token Layout.tls Layout.sent
  refine ⟨clear _ _ _, ?_, ?_, ?_, ?_⟩
  all_goals rw [write_other _ ⟨l.conn + 4, 4, 0⟩ _ _ (by simp only [WriteApart]; omega)]
  · rw [write_other _ ⟨l.conn + 328, 8, 0⟩ _ _ (by simp only [WriteApart]; omega),
      write_other _ ⟨l.conn + 2192, 8, 0⟩ _ _ (by simp only [WriteApart]; omega)]
    exact clear _ _ _
  · rw [write_other _ ⟨l.conn + 328, 8, 0⟩ _ _ (by simp only [WriteApart]; omega)]
    exact clear _ _ _
  · exact clear _ _ _
  · rw [write_other _ ⟨l.conn + 328, 8, 0⟩ _ _ (by simp only [WriteApart]; omega),
      write_other _ ⟨l.conn + 2192, 8, 0⟩ _ _ (by simp only [WriteApart]; omega),
      write_other _ ⟨l.conn + 2032, 8, 0⟩ _ _ (by simp only [WriteApart]; omega)]

/-- A witness for the machine proof. The intermediate heaps are constructed
    from the disjoint input resources and carry no execution assumptions. -/
inductive Schedule (l : Layout) (n : Nat) (f : Fields) (ss : List Member) :
    {m : Bytes} → Heap m n → Bytes → Prop where
  | done {m u v : Bytes} {h : Heap m n} {k : Heap u n} {g : Heap v n}
      (pre : Execute n h (effects l f) k)
      (walk : Walk l n k ss g) : Schedule l n f ss h (finish l v)

theorem total (input : Input l h f ss) :
    ∃ out, Schedule l n f ss h out ∧ Result l n f ss m out ∧
      ∃ g : Heap out n, Transfer h g (owned l f ss) := by
  obtain ⟨distinct, pending, _⟩ := List.nodup_append.mp
    (show ((effects l f).flatMap Effect.blocks ++ ss.flatMap Member.blocks).Nodup from input.separate)
  obtain ⟨mid, k, pre⟩ := execute h (safe input.directory.bounds) distinct input.live
  obtain ⟨last, g, walk⟩ := (pre.ready input).walk pending
  obtain ⟨retired, tr, empty⟩ := walk.retired
  obtain ⟨final, exit⟩ := finish_transfer g empty.bounds
  have owned := (pre.result.2.trans tr).trans exit
  rw [List.append_nil] at owned
  exact ⟨_, .done pre walk, ⟨mid, last, pre.result.1, retired, rfl⟩, final, owned⟩

end Quic.ConnFree
